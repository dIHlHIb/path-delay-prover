#!/usr/bin/env python3
"""Build in a fresh temporary directory. Only a successful check yields a result."""
import argparse
from fractions import Fraction
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent

def guard():
    flag = os.getenv('PDP_PAUSE')
    if flag and (os.path.lexists(flag) or shutil.disk_usage('.').free < 4_950_000_000):
        raise SystemExit('Paused or low disk')

def call(*args, ok=True):
    guard()
    p = subprocess.run(list(map(str,args)), text=True, capture_output=True)
    if ok and p.returncode:
        raise SystemExit(p.stderr.strip() or f'{args[0]} failed ({p.returncode})')
    return p

def build(folder, names):
    for name in names:
        switches = ['-ftrapv'] if name=='check' else ['-ffp-contract=off']
        call(os.environ.get('CXX','c++'), '-std=c++17', '-O3', '-Wall', '-Wextra',
             *switches, ROOT/'src'/(name+'.cpp'), '-o', folder/name)

def replay(folder, net, cert):
    msg = call(folder/'check', net, cert).stdout.split()
    assert len(msg)==8 and msg[0]=='ACCEPT' and msg[3]=='/' and msg[5:7]==['ps','slabs']
    a,b,q = map(int,(msg[1],msg[2],msg[4]))
    assert a<b and q>0 and int(msg[7])>0
    return Fraction(a,q),Fraction(b,q)

def make(folder, net, steps, mode='pair'):
    for m in steps:
        candidate=folder/'current.cert'
        candidate.unlink(missing_ok=True)
        result=call(folder/'propose',net,m,mode,candidate,ok=False)
        if result.returncode:
            if result.returncode==2:
                continue
            raise SystemExit(result.stderr.strip() or 'Proposal failed')
        return replay(folder,net,candidate)
    raise SystemExit('Inconclusive. No accepted proof on the requested grids.')

def digits(q,places=6,side=0):
    """Fixed decimal. Lower/upper directed by side -1/+1, else nearest."""
    scale=10**places
    x=q*scale
    v=x//1 if side<0 else -(-x//1) if side>0 else round(x)
    return ('-' if v<0 else '')+f'{abs(v)//scale}.{abs(v)%scale:0{places}d}'

def main():
    if not __debug__:
        raise SystemExit('Assertions required. Disable Python optimization.')
    cli=argparse.ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest='action',required=True)
    for verb in ('prove','check'):
        command=sub.add_parser(verb)
        command.add_argument('net',type=Path)
        command.add_argument('cert',type=Path)
        if verb=='prove':
            command.add_argument('--grid',type=int)
            command.add_argument('--mode',choices=['pair','voltage'],default='pair')
    sub.add_parser('test')
    compare=sub.add_parser('compare',help='Check one recorded witness against both common vertices')
    compare.add_argument('path',choices=[f'r{i:02}' for i in range(1,31)])
    repro=sub.add_parser('reproduce')
    repro.add_argument('--save',type=Path,help='New directory for regenerated tables and point data')
    start=time.monotonic()
    args=cli.parse_args()
    guard()
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp).resolve()
        if args.action=='compare':
            from benchmark import compare_one
            build(d,['check','propose'])
            compare_one(d,args.path)
            return
        if args.action in ('test','reproduce'):
            build(d,['check','propose','sample'])
            from tests_local import tests
            tests(d)
            if args.action=='reproduce':
                from benchmark import reproduce
                reproduce(d,args.save)
            print(f'Elapsed {time.monotonic()-start:.1f} seconds')
            return
        if args.action=='check':
            build(d,['check'])
            lo,hi=replay(d,args.net,args.cert)
        else:
            if os.path.lexists(args.cert):
                cli.error('Choose a fresh output file')
            build(d,['check','propose'])
            lo,hi=make(d,args.net,[args.grid] if args.grid is not None else [20,32,40,64,100],args.mode)
            with args.cert.open('xb') as dst, (d/'current.cert').open('rb') as src:
                shutil.copyfileobj(src,dst)
            assert (lo,hi)==replay(d,args.net,args.cert)
        print(f'Proved first half-supply delay [{digits(lo,6,-1)}, {digits(hi,6,1)}] ps')
        print(f'Exact endpoints in ps  {lo}  {hi}')

if __name__=='__main__':
    main()
