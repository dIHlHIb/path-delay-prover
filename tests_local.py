"""Format, identity, boundary and strictness regressions."""
from fractions import Fraction as Q
import struct
from run import ROOT,call,make,replay,guard
import reference

def tests(d):
    net=d/'test.net'
    cert=d/'test.cert'
    examples=ROOT/'examples'
    chain=examples/'chain.net'
    assert make(d,chain,[20])==(Q('42.550953'),Q('65.3491685'))
    original=(d/'current.cert').read_bytes()
    first=original.split(b'\n',10)[-1]
    pos=len(original)-len(first)
    lower,_,upper=struct.unpack_from('<qqq',original,pos)
    assert lower<upper
    count=0
    def reject(model,blob,reason):
        nonlocal count
        net.write_bytes(model)
        cert.write_bytes(blob)
        result=call(d/'check',net,cert,ok=False)
        assert result.returncode>0 and reason in result.stderr and 'ACCEPT' not in result.stdout,result
        count+=1
    text=chain.read_bytes()
    for off,value,why in [(0,upper+1,'crossed'),(16,lower,'non-strict'),
                          (0,-2**63,'control'),(0,-2*10**12,'control')]:
        altered=bytearray(original)
        struct.pack_into('<q',altered,pos+off,value)
        reject(text,altered,why)
    for bad,reason in [(original[:-1],'truncated'),(original+b'!','trailing'),
                       (original.replace(b'PDP1',b'PDP2',1),'header'),
                       (original.replace(b'20 1',b'20\0junk 1',1),'unsupported'),
                       (b'x'*10000+original,'header')]:
        reject(text,bad,reason)
    for a,b in [(b'9000',b'9001'),(b'975',b'976'),(b' 80 ',b' 79 '),
                (b'NAND2',b'NOR2'),(b'NOR2',b'NAND2'),(b'-30',b'-29'),
                (b'9000 11000',b'11000 11000')]:
        reject(text.replace(a,b,1),original,'mismatch')
    # Change a magnitude in BOTH files, retaining valid text and original controls.
    reject(text.replace(b'-30 30',b'95 100',1),
           original.replace(b'-30 30',b'95 100',1),'non-strict')
    for a,b,why in [(b'9000 11000',b'9000+11000','integer'),
                    (b'30 -30',b'30-30','integer'),(b'-30 30',b'30 -30','integer'),
                    (b'9000',b'+-9000','sign'),(b'9000',b'9000\x00','ASCII'),
                    (b'INV ',b'XOR ','unknown'),(b'975 1025  80',b'500 1025 420','sum'),
                    (b'NAND2 ',b'NAND2 LOW ','integer'),(b'NOR2 ',b'NOR2 HIGH ','integer'),
                    (b'NAND2 ',b'NAND2(A,A) ','unknown'),(b'9000',b'1'*8193,'unreadable')]:
        reject(text.replace(a,b,1),original,why)
    row=b'INV 1000 1000 0 0 0 0 0\n'
    for tail,why in [(row*33,'too many stages'),(row+b'RAMP 9000 9000','unknown'),
                     (row+b'NAND2 900 900 0 0 0 0 0','missing'),
                     (row+b'NOR2 900 900 0 0 0 0 0 0 0 0 0 1','extra')]:
        reject(b'RAMP 10000 10000\n'+tail,original,why)
    net.write_bytes(text.rstrip())
    cert.write_bytes(original)
    replay(d,net,cert)
    # Input boxes touching at a point must cover that point independently.
    parts=[]
    for t in ('9000 10000','10000 11000','10000 10000'):
        for load in ('990 1000','1000 1010','1000 1000'):
            net.write_text(f'RAMP {t}\nINV {load} 0 0 0 0 0\n')
            parts.append(make(d,net,[32]))
    assert max(a for a,b in parts)<=min(b for a,b in parts)
    # Check both stack orientations with asymmetric offsets and zero-width parameters.
    for g,h in [('NAND2','NOR2'),('NOR2','NAND2')]:
        model=(examples/'point.net').read_text().replace('NAND2','FIRST').replace('NOR2',h).replace('FIRST',g)
        net.write_text(model)
        interval=make(d,net,[20])
        assert interval==reference.check(model,(d/'current.cert').read_bytes(),guard)
        numerical=Q(call(d/'sample',net,0).stdout.splitlines()[0].split()[3])
        assert interval[0]<=numerical<=interval[1]
    lo,hi=make(d,examples/'ramp.net',[32])
    assert 0<lo<hi<Q('14.5')
    print(f'{count} rejections, contact, fixed parameters, independent stack checks and in-ramp hit passed',flush=True)
