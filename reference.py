"""Independent, slow face check for a small paired example.

Only accepts canonical rows as provided by this package. Use on fixed trusted
test files. Unlimited integers, recomputing a scalar elimination on each face.
"""
from fractions import Fraction
from struct import iter_unpack
from pathlib import Path
from itertools import product
from sys import argv

S = 10**12
H = S//2
SIGNS = (-1,1)
ZERO = (0,0,0)
ONE = (S,S,S)

def fix(v):
    return {-1:v,1:v}

def ceil(a,b):
    assert b>0
    return -((-a)//b)

def quotient(a,d):
    return max(ceil(a,b) for b in d)

def times(a,d):
    return max(a*b for b in d)

# Use the same precision in choosing between entire candidate curves.
# One unit at the left endpoint can change which curve gets selected.
def milli(a):
    return 1000*ceil(a,1000)

def narrow(box,s,vector,force=False):
    # Relax if necessary. Replace one entire side or leave it as is.
    safe = tuple(s*max(s*u,v) for u,v in zip(box[-s],vector))
    if force or s*(safe[0]-box[s][0])<0:
        return {s:safe,-s:box[-s]}
    return box

def transistor(s,t,k,offset,p,q,gate):
    """Numerator of signed current bound with common denominator 400*S."""
    p,q = p[-s],q[s]
    th = [(350+a)*(S//1000) for a in offset]
    err = 0
    for sign,v in [(s*t,q),(-s*t,p)]:
        lines = [[t*(a+b-S)-th[0] for a,b in zip(g,v)] for g in gate.values()]
        peak = max(0,*map(max,lines))
        bend = max(abs(a-2*b+c) for a,b,c in lines)
        span = max(abs(a-c) for a,b,c in lines)
        err += 2*peak*bend
        if sign<0:
            err += min(span**2,4*peak**2)
    def bound(j,g,h):
        def square(u,v,a):
            return max(0,t*(u+v[j]-S)-a)**2
        # Enumerate all four choices irrespective of region or polarity.
        return k*(err+4*max(s*t*(square(u,q,a)-square(u,p,a))
                            for u,a in product((g,h),th)))
    return bound, [s*t*(q[j]-p[j]) for j in (0,2)]

def current(gate,*devices):
    for end,j in enumerate((0,2)):
        a,b = gate[-1][j],gate[1][j]
        assert a<=b
        n = 16 if len(devices)==2 and devices[0][1][end]*devices[1][1][end]<0 else 1
        def tile(i):
            l = a+(b-a)*i//n
            r = a+ceil((b-a)*(i+1),n)
            return sum(fun(j,l,r) for fun,_ in devices)
        yield ceil(max(map(tile,range(n))),400*S)

def check(net,cert,guard=lambda: None):
    assert __debug__
    rows = [line.split('#')[0].split() for line in net.splitlines()]
    rows = [r for r in rows if r]
    header,data = cert.split(b'\n',1)
    version,grid,paired = header.split()
    assert version==b'PDP1' and paired==b'1'
    m = int(grid)
    assert m>0 and S%(20*m)==0
    text = ''.join(' '.join(r)+'\n' for r in rows).encode()
    assert data.startswith(text)
    stream = iter_unpack('<qqqq',data[len(text):])
    T = tuple(map(int,rows[0][1:]))
    n = len(rows)-1
    C,link,gate,threshold = {},{n+1:0},{},{}
    stack,prev,order = {},{},[]
    for i,row in enumerate(rows[1:],1):
        gate[i]=row[0]
        l,h,link[i],*offset = map(int,row[1:])
        C[i]=(l,h)
        threshold[i]=list(zip(offset[::2],offset[1::2]))
        # Side input is high on NAND, low on NOR. Its series device
        # connects to ground on NAND and to supply on NOR.
        falling = i%2
        stack[i] = 0 if gate[i]=='INV' else (1 if falling==(gate[i]=='NAND2') else -1)
        for key in 'xy'+('z' if stack[i] else '')+('w' if stack[i]==1 else ''):
            order.append((i,key))
            prev[i,key]=fix(S if key=='z' and stack[i]>0 else 0)
    # Left/right pivots in aF, with extra decimal precision.
    def pivot(i,d,c):
        a,b = C[i]
        lo = a*S-ceil((c*S)**2,d[0])
        hi = b*S-(c*S)**2//d[1]
        assert 0<lo<=hi
        return lo,hi
    left,right = {1:tuple(a*S for a in C[1])},{n+1:(1,1)}
    for i in range(2,n+1):
        left[i]=pivot(i,left[i-1],link[i])
    for i in reversed(range(1,n+1)):
        right[i]=pivot(i,right[i+1],link[i+1])
    start=None
    for step in range(1500*m):
        if step%16==0: guard()
        speed = T if step<10*m else (10000,10000)
        B = {}
        for key in order:
            v = next(stream)
            B[key] = {s:(prev[key][s],*v[j:j+2]) for s,j in [(-1,0),(1,2)]}
            assert all(l<=h for l,h in zip(B[key][-1],B[key][1]))
            prev[key] = {s:B[key][s][2] for s in SIGNS}
        x = {i:B[i,'x'] for i in C}
        x[0] = fix(tuple(min(S,(2*step+j)*S//(20*m)) for j in range(3)))
        x[n+1] = fix(ZERO)
        V = x.copy()
        for i in C:
            for s in SIGNS:
                limit = [s*B[i,'y'][s][j]+quotient(milli(-s*link[i]*x[i-1][-s][j])+
                         milli(-s*link[i+1]*x[i+1][-s][j]),C[i]) for j in range(3)]
                V[i] = narrow(V[i],s,limit)

        def flux(i,s,u,v,z,what):
            k = 56 if i%2 else 42
            t = stack[i]
            def device(idx,sgn,pol,p,q,g):
                return transistor(sgn,pol,k if pol==1 else 98-k,threshold[i][idx],p,q,g)
            d = device(0,s,1,v,z if t==1 else fix(ONE),u)
            o = device(1,s,-1,v,z if t==-1 else fix(ZERO),u)
            parts = [current(u,d,o)]
            if t:
                rail,other = (fix(ONE),fix(ZERO)) if gate[i]==('NAND2' if i%2 else 'NOR2') else (fix(ZERO),fix(ONE))
                fixed = current(rail,device(2,s,t,z,rail,rail))
                off = current(rail,device(3,s,-t,v,other,rail))
                if what=='z':
                    parts=[fixed,current(u,device(int(t<0),-s,t,v,z,u))]
                elif what=='w':
                    parts=[fixed,off,current(u,o)]
                else:
                    parts.append(off)
            return [ceil(times(sum(a),speed),10000) for a in zip(*parts)]
        def node(i):
            return B.get((i,'z'),fix(ZERO))
        bulk = {(i,s):flux(i,s,V[i-1],V[i],node(i),'x') for i in C for s in SIGNS}
        for (i,key),band in B.items():
            for s in SIGNS:
                u,v,z = V[i-1],V[i],node(i)
                if key=='z':
                    z=fix(z[s])
                elif key=='x':
                    v=fix(band[s])
                    if i>1 and link[i]>=15:
                        lim=[ceil(milli(times(s*(B[i,'y'][s][j]-v[s][j]),C[i]))+
                                  milli(-s*link[i+1]*x[i+1][-s][j]),link[i]) for j in range(3)]
                        if max(lim)<145*S//100:
                            u=narrow(u,s,lim)
                else:
                    lim=[]
                    for j in range(3):
                        adj = milli(s*link[i]*u[s][j])+milli(s*link[i+1]*x[i+1][s][j])
                        if key=='w':
                            adj+=milli(s*250*(z[s][j]-S))
                        lim.append(quotient(adj,C[i])-s*band[s][j])
                    v=narrow(v,-s,lim,key=='y')
                    if stack[i]==1:
                        r=s if key=='y' else -s
                        z=narrow(z,r,[r*S+4*ceil(times(r*(B[i,'w'][s][j]-
                              B[i,'y'][s][j]),C[i]),1000) for j in range(3)])
                f=flux(i,s,u,v,z,key)
                for j in (0,1):
                    if key!='x':
                        bound=quotient(1000*f[j],(250,) if key=='z' else C[i])
                    else:
                        # Rebuild messages for this particular face and endpoint.
                        a = s*(-1)**i * (S//10 if step<10*m else 0)
                        for r in range(1,i):
                            sign=s*(-1)**(i-r)
                            force=bulk[r,sign]
                            if r==i-1 and u!=V[r]:
                                force=flux(r,sign,x[r-1],u,node(r),'x')
                            a=quotient(S*(1000*force[j]+link[r]*a),left[r])
                        b=0
                        for r in range(n,i,-1):
                            sign=s*(-1)**(r-i)
                            force=bulk[r,sign] if r>i+1 else flux(r,sign,v,x[r],node(r),'x')
                            b=quotient(S*(1000*force[j]+link[r+1]*b),right[r])
                        lo,hi=left[i]
                        square=(S*link[i+1])**2
                        den=(lo-ceil(square,right[i+1][0]),hi-square//right[i+1][1])
                        bound=quotient(S*(1000*f[j]+link[i]*a+link[i+1]*b),den)
                    assert s*2*m*(band[s][j+1]-band[s][j])>bound,(step,i,key,s,j,s*2*m*(band[s][j+1]-band[s][j]),bound)
        # Direct grid scan at fixed resolution only on the two boundary slabs.
        l,h=x[n][-1],x[n][1]
        R=100000
        def value(a,j):
            return a[0]*(R-j)**2+2*a[1]*j*(R-j)+a[2]*j**2
        if start is None and max(h)>=H:
            j=next(j for j in range(R,-1,-1) if h[0]<H and
                   h[0]*(R-j)+h[1]*j<R*H and value(h,j)<H*R**2)
            start=Fraction(step*R+j,m*R)
        if l[-1]>H:
            assert next(stream,None) is None and start is not None
            j=next(j for j in range(R+1) if value(l,j)>H*R**2)
            end=Fraction(step*R+j,m*R)
            def clock(t,r):
                return Fraction(r,10000)*(min(t,10)-5)+max(0,t-10)
            return min(clock(start,t) for t in T),max(clock(end,t) for t in T)
    raise ValueError('No crossing')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required')
    print(check(Path(argv[1]).read_text(),Path(argv[2]).read_bytes()))
