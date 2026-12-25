"""Deterministic specimen reconstruction and rational comparison arithmetic."""
import csv
import random
from itertools import islice
from fractions import Fraction as Q
from statistics import mean
from run import ROOT,call,guard,make,digits

def population():
    rng=random.Random(8501)
    for k in range(1,31):
        T=rng.randrange(7000,13001)
        stages=[]
        for i in range(8):
            gate=['INV','NAND2','NOR2'][rng.randrange(3)]
            c=rng.randrange(900,1201)
            stages.append((gate,c-35,c+35,rng.randrange(91)))
        yield 'r%02d'%k,(T-1000,T+1000),stages
    for n in (8,16,32):
        yield 'inv100_'+str(n),(10000,10000),[('INV',1000,1000,100)]*n
        for c in (50,80):
            motif=['INV','NAND2','NOR2','NOR2','NAND2','INV','INV','INV']
            yield 'mix%d_%d'%(c,n),(9000,11000),[(g,975,1025,c) for g in motif]*(n//8)
def words(seed):
    mask=(1<<32)-1
    v=[seed]
    for i in range(1,624):
        v.append((1812433253*(v[-1]^(v[-1]>>30))+i)&mask)
    while True:
        for i in range(624):
            t=(v[i]&2**31)|(v[(i+1)%624]&(2**31-1))
            a=v[i]=v[(i+397)%624]^(t>>1)^(0x9908b0df if t&1 else 0)
            a^=a>>11
            a^=(a<<7)&0x9d2c5680
            a^=(a<<15)&0xefc60000
            yield a^(a>>18)
def specimen(T,stages,which,sim,key):
    # True for load, ramp or device pulling towards the target level.
    directions=[True]
    for i,(g,*_) in enumerate(stages,1):
        directions.extend((True,True,False))
        if g!='INV':
            nchannel=(g=='NAND2')
            directions.extend((nchannel==bool(i%2),nchannel!=bool(i%2)))
    dim=len(directions)
    if which=='mcWinner':
        idx=int(sim['MC'][3])
        assert 0<=idx<1000
        draws=islice(words(85000+int(key[1:])),dim*idx,dim*(idx+1))
    elif which!='box':
        bits=sim[which][3]
        assert len(bits)==dim and not set(bits)-set('01')
        if which in ['FF','SS','orderedSlow','orderedFast']:
            check=''.join(str(int((which in ['SS','orderedSlow']) == (d or which in ['SS','FF']))) for d in directions)
            assert check==bits
        draws=iter(bits)
    def pair(a,b):
        if which=='box':return (a,b)
        if which=='mcWinner':
            den=2**32
            f=next(draws)
            x=a*den+f*(b-a)
            return x//den,-(-x//den)
        return ((a,b)[int(next(draws))],)*2
    lines=[('RAMP',*pair(*T))]
    for g,a,b,l in stages:
        row=[g,*pair(a,b),l]
        for _ in range(2 if g=='INV' else 4):row.extend(pair(-30,30))
        lines.append(row)
    return ''.join(' '.join(map(str,line))+'\n' for line in lines)

# Fixed final proof grids. The SS and witness grids were refined to resolve
# small separations. No path or corner changes with the proof resolution.
DETAIL=[160,80,80,80,64,100,80,64,80,250,125,125,50,50,64,
        80,125,80,400,80,64,200,64,64,80,64,40,50,400,80]

def plan(key):
    if not key.startswith('r'):
        return {'box':(20,'pair'),'slow':(25,'pair'),'fast':(25,'pair')}
    fine=DETAIL[int(key[1:])-1]
    return {'box':(32 if key=='r13' else 20,'pair'),
            'fast':(20,'voltage'),'slow':(fine,'voltage'),
            'SS':(fine,'voltage'),'FF':(16,'voltage'),
            'orderedSlow':(40,'voltage'),'orderedFast':(16,'voltage'),
            'mcWinner':(20,'pair')}

def evaluate(d,key,T,stages,save):
    net=d/'case.net'
    model=specimen(T,stages,'box',{},key)
    net.write_text(model)
    batch=key.startswith('r')
    raw=call(d/'sample',net,85000+int(key[1:]) if batch else 0).stdout
    sim={k:v for k,*v in map(str.split,raw.splitlines())}
    if save:
        (save/(key+'.net')).write_text(model)
        (save/(key+'.txt')).write_text(raw)
    intervals={}
    for which,(grid,mode) in plan(key).items():
        net.write_text(specimen(T,stages,which,sim,key))
        intervals[which]=make(d,net,[grid],mode)
        if which!='box':
            est=Q(sim['MC' if which=='mcWinner' else which][2])
            a,b=intervals[which]
            assert a<=est<=b,(key,which,a,est,b)
    return summarize(key,sim,intervals),sim

def summarize(key,sim,B):
    L,U=B['box']
    F,S=B['fast'][1],B['slow'][0]
    assert 0<L<=F<S<=U
    R=Q(sim['slow'][2])
    row=dict(path=key,lower_ps=L,upper_ps=U,fast_upper_ps=F,slow_lower_ps=S,
             spread_min_ps=S-F,width_ratio_cap=(U-L)/(S-F),
             excess_cap_pct=100*(U/S-1),search_ps=R,excess_est_pct=100*(U/R-1))
    if not key.startswith('r'):
        return row
    assert sim['MC'][3]==sim['MC'][4]
    for label,keys in [('corner',('FF','SS')),('opposed',('orderedFast','orderedSlow')),
                       ('selected',('mcWinner',))]:
        a,b=map(max,zip(*(B[k] for k in keys)))
        t=max(Q(sim['MC' if k=='mcWinner' else k][2]) for k in keys)
        assert 0<a<=t<=b<=U and t<=R
        row[label+'_upper_ps']=b
        row[label+'_margin_ps']=max(Q(0),S-b)
        row[label+'_est_ps']=t
        row[label+'_est_pct']=100*(1-t/R)
        row[label+'_min_pct']=max(Q(0),100*(1-b/S))
        row[label+'_max_pct']=100*(1-a/U)
    t=Q(sim['MC'][2])
    row['reported_min_pct']=100*(1-t/S)
    row['reported_max_pct']=100*(1-t/U)
    row['winner_index']=sim['MC'][3]
    row['grid_change_ps']=Q(sim['MC'][5])
    for j,k in enumerate(['prefix10','prefix100','vertices1000'],6):
        row[k+'_est_pct']=100*(1-Q(sim['MC'][j])/R)
    return row

def format_row(row):
    result={}
    for k,v in row.items():
        if isinstance(v,str):
            result[k]=v
        elif k.endswith(('_min_pct','_margin_ps','_lower_ps','_min_ps')) or k=='lower_ps':
            result[k]=digits(v,11,-1)
        elif k.endswith(('_max_pct','_upper_ps','_cap','_cap_pct')) or k in ('upper_ps','grid_change_ps'):
            result[k]=digits(v,11,1)
        else:
            result[k]=digits(v,8)
    return result

def table(name,rows,save):
    formatted=[format_row(r) for r in rows]
    if save:
        with (save/name).open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=formatted[0],lineterminator='\n')
            w.writeheader()
            w.writerows(formatted)
    baseline=ROOT/name
    if baseline.exists():
        with baseline.open() as f:
            reference=list(csv.DictReader(f))
        assert len(reference)==len(formatted)
        for a,b in zip(reference,formatted):
            assert a.keys()==b.keys()
            for k in a:
                if k=='search_ps' or '_est_' in k or k.startswith('reported_') or k=='grid_change_ps':
                    assert abs(Q(a[k])-Q(b[k]))<=Q(1,10**7),(a['path'],k,a[k],b[k])
                else:
                    assert a[k]==b[k],(a['path'],k,a[k],b[k])
    elif not save:
        raise SystemExit(f'Missing {name}')

def statistics(rows):
    assert len(rows)==30
    avg=lambda k:mean(row[k] for row in rows)
    for k in ('corner','opposed','selected'):
        margin=[r[k+'_margin_ps'] for r in rows if r[k+'_margin_ps']>0]
        print(k,len(margin),'strict. Separation range (ps)',digits(min(margin),11),digits(max(margin),11))
        print('  estimated mean %',digits(avg(k+'_est_pct'),5),'mean gap (ps)',
              digits(avg('search_ps')-avg(k+'_est_ps'),9),'certified mean %',
              digits(avg(k+'_min_pct'),5,-1),digits(avg(k+'_max_pct'),5,1))
    print('Reported MC numbers, certified mean %',digits(avg('reported_min_pct'),3,-1),
          digits(avg('reported_max_pct'),3,1))
    print('Proof excess, mean % at most',digits(avg('excess_cap_pct'),3,1))
    print('Estimated shortfall %, samples 10 / 100 / 1000 / 1000 vertices',
          *(digits(avg(k+'_est_pct'),5) for k in ('prefix10','prefix100','selected','vertices1000')))
    assert [r['path'] for r in rows if r['corner_margin_ps']==0]==['r27']
    assert all(r['opposed_margin_ps']>0 and r['selected_margin_ps']>0 for r in rows)
    assert max(r['grid_change_ps'] for r in rows)<Q('0.000316')

def reproduce(d,save):
    if save:
        save.mkdir()
    random_rows,lengths,witnesses=[],[],[]
    accepted=0
    for key,T,stages in population():
        guard()
        row,sim=evaluate(d,key,T,stages,save)
        if key.startswith('r'):
            witnesses.append(witness(key,stages,sim))
        accepted+=len(plan(key))
        (random_rows if key.startswith('r') else lengths).append(row)
        print(key,digits(row['lower_ps'],6,-1),digits(row['upper_ps'],6,1),
              'ps, certificates checked',accepted,flush=True)
    assert accepted==267
    table('comparison.csv',random_rows,save)
    table('lengths.csv',lengths,save)
    table('witnesses.csv',witnesses,save)
    statistics(random_rows)
    for n in (8,16,32):
        cap=max(r['width_ratio_cap'] for r in lengths if r['path'].endswith('_'+str(n)))
        print(n,'stages, width / spread at most',digits(cap,3,1))

def witness(key,stages,sim):
    names=['ramp']
    for i,(gate,*_) in enumerate(stages,1):
        names.extend([f'{i}.load',f'{i}.drive',f'{i}.oppose'])
        if gate!='INV':
            names.extend([f'{i}.partner',f'{i}.parallel'])
    bits=sim['slow'][3]
    assert len(names)==len(bits)
    changes=[name for name,b in zip(names,bits) if b=='0']
    assert len(changes)<=4 and all(k.endswith('.oppose') or
           (key,k) in [('r24','4.partner'),('r28','5.partner')] for k in changes)
    return dict(path=key,slow_bits=bits,changed_from_SS=' '.join(changes) or 'none',
                fine_grid=str(plan(key)['slow'][0]))

def compare_one(d,key):
    """Reconstruct the witness without an optimizer or any floating ranking."""
    _,T,stages=next(r for r in population() if r[0]==key)
    def read(name):
        with (ROOT/name).open() as f:
            return next(r for r in csv.DictReader(f) if r['path']==key)
    w=read('witnesses.csv')
    bits=w['slow_bits']
    sim={k:[None,None,None,b] for k,b in
         [('SS','1'*len(bits)),('FF','0'*len(bits)),('slow',bits)]}
    assert witness(key,stages,sim)==w
    B={}
    for k in ('FF','SS','slow'):
        f=d/(k+'.net')
        f.write_text(specimen(T,stages,k,sim,key))
        grid,mode=plan(key)[k]
        a,b=B[k]=make(d,f,[grid],mode)
        print(k,'[',digits(a,11,-1),',',digits(b,11,1),'] ps')
    r=read('comparison.csv')
    upper=max(B['FF'][1],B['SS'][1])
    lower=B['slow'][0]
    assert digits(upper,11,1)==r['corner_upper_ps'] and digits(lower,11,-1)==r['slow_lower_ps']
    gap=lower-upper
    assert digits(max(Q(0),gap),11,-1)==r['corner_margin_ps']
    print('Changed from SS',w['changed_from_SS'])
    if gap>0:
        print('Proved separation at least',digits(gap,11,-1),'ps')
    else:
        print('No strict separation proved.')
