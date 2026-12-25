// Standalone arithmetic replay. Build with -ftrapv. No floating point in the proof.
// S = 10^12. Signed bounds are upper bounds on sign * quantity.
#include "path.h"
#include <array>
#include <iostream>
using I=long long;
using Wide=__int128;
using Poly=array<I,3>;
using Box=array<Poly,2>;
using Edge=array<I,2>;
static int slab;
static void test(bool ok,const char *reason){
    if(!ok){fprintf(stderr,"reject at slab %d: %s\n",slab,reason);exit(2);}
}
I up(Wide n,I d){
    test(d>0,"singular");
    Wide v=n>0?(n+d-1)/d:n/d;
    test(v>=-100000*S&&v<=100000*S,"range");
    return I(v);
}
I dot(I a,I b){return up(Wide(a)*b,S);}
struct Span{
    I low,high;
    I mul(I v)const{return dot(v,v<0?low:high);}
    I div(I v)const{return up(Wide(v)*S,v>0?low:high);}
    Edge times(Edge e)const{return {mul(e[0]),mul(e[1])};}
    Edge solve(Edge e)const{return {div(e[0]),div(e[1])};}
};
Span cap(Range a){return {a.l*(S/1000),a.h*(S/1000)};}
Edge plusEdge(Edge a,Edge b,I scale=S){
    for(int j=0;j<2;j++)a[j]+=dot(scale,b[j]);
    return a;
}
Box fixedBox(I v){return {Poly{v,v,v},Poly{v,v,v}};}
const Box ground=fixedBox(0),supply=fixedBox(S);
// One signed current. The sign of the diffusion difference decides which
// threshold and gate endpoint to use, including in reverse conduction.
struct Device{
    int pol,weight; // weight includes the sign and polarity, units .01
    I low,high;
    Poly p,q;
    Device(int s,int t,int k,Range th,const Box& out,const Box& src):
      pol(t),weight(s*t*k),low((350+th.l)*(S/1000)),high((350+th.h)*(S/1000)),
      p(out[s<0]),q(src[s>0]){}
    Wide pad(const Box& u) const{
        Wide z=0;
        for(int j:{-1,1}){
            const Poly& v=j>0?q:p;
            I span=0,bend=0,peak=0;
            for(auto &b:u){
                Poly t;
                for(int l=0;l<3;l++){
                    t[l]=pol*(b[l]+v[l]-S)-low;
                    peak=max(peak,t[l]);
                }
                span=max(span,abs(t[0]-t[2]));
                bend=max(bend,abs(t[0]+t[2]-2*t[1]));
            }
            z+=2*Wide(peak)*bend;
            if(j*weight<0)z+=min(Wide(span)*span,4*Wide(peak)*peak);
        }
        return abs(weight)*z;
    }
    bool wantsHigh(int l)const{return weight*(q[l]-p[l])>=0;}
    Wide at(int l,I a,I b)const{
        bool take=wantsHigh(l);
        I gate=take?b:a,th=take==(pol>0)?low:high;
        I A=max(0LL,pol*(gate+q[l]-S)-th);
        I B=max(0LL,pol*(gate+p[l]-S)-th);
        return Wide(weight)*(Wide(A)*A-Wide(B)*B);
    }
};
Edge current(const Box& gate,Device a,const Device *b=nullptr){
    Wide err=a.pad(gate)+(b?b->pad(gate):0);
    Edge ans;
    for(int l:{0,2}){
        I u=gate[0][l],v=gate[1][l];
        test(u<=v,"gate order");
        Wide best=a.at(l,u,v);
        if(b){
            best+=b->at(l,u,v);
            if(a.wantsHigh(l)!=b->wantsHigh(l) && b->q[l]!=b->p[l] && a.q[l]!=a.p[l]){
                Wide top=-(Wide(1)<<120);
                for(int j=0;j<16;j++){
                    I L=u+((v-u)*j)/16,H=u+((v-u)*(j+1)+15)/16;
                    top=max(top,a.at(l,L,H)+b->at(l,L,H));
                }
                best=top;
            }
        }
        ans[l/2]=up(4*best+err,400*S);
    }
    return ans;
}
struct Gate{
    const Stage &a;
    int k,t;
    Gate(const Net& p,int i):a(p.g[i]),k(i%2?56:42),t(a.stack){}
    Edge injection(int s,const Box& u,const Box& v,const Box& z,int which=0)const{
        Device drive(s,1,k,a.th[0],v,t==1?z:supply);
        Device oppose(s,-1,98-k,a.th[1],v,t==-1?z:ground);
        if(!t)return current(u,drive,&oppose);
        const Box &on=t==1?supply:ground;
        Device rail(s,t,t==1?k:98-k,a.th[2],z,on);
        if(which==2){
            Device series(-s,t,t==1?k:98-k,a.th[t<0],v,z);
            return plusEdge(current(u,series),current(on,rail));
        }
        Device off(s,-t,t==1?98-k:k,a.th[3],v,t==1?ground:supply);
        Edge result=current(on,off);
        if(which==3){
            test(t==1,"wrong stack");
            return plusEdge(result,plusEdge(current(on,rail),current(u,oppose)));
        }
        return plusEdge(result,current(u,drive,&oppose));
    }
};
// Eliminate one neighbor whose reduced diagonal is d.
Span reduce(Span a,I link,Span d){
    if(link){
        test(d.low>0 && d.high>=d.low,"pivot");
        a.low-=up(Wide(link)*link,d.low);
        a.high+=up(-Wide(link)*link,d.high);
    }
    test(a.low>0 && a.high>=a.low,"diagonal");
    return a;
}
// A proposed upper limit on sign*x may replace the current limit on the
// ENTIRE slab. Restoring control order can only weaken that candidate.
void restrictSide(Box &x,int s,Poly limit,bool force=false){
    auto& old=x[s>0];
    for(int j=0;j<3;j++)limit[j]=max(limit[j],s*x[s<0][j]);
    if(force||limit[0]<s*old[0])
        for(int j=0;j<3;j++)old[j]=s*limit[j];
}
struct Replay{
    const Net& p;
    int m,n,mode;
    Box x[N+2]{},y[N+2]{},z[N+2]{},w[N+2]{},box[N+2]{};
    I c[N+2]{};
    Span D[N+2]{},left[N+2]{},right[N+2]{},pivot[N+2]{};
    Edge prefix[N+2][2]{},suffix[N+2][2]{};
    vector<Box*> order;
    Replay(const Net& net,int grid,int paired):p(net),m(grid),n(p.n),mode(paired){
        for(int i=1;i<=n;i++){
            const Stage &a=p.g[i];
            c[i]=a.c*(S/1000);D[i]=cap(a.load);
            left[i]=i==1?D[i]:reduce(D[i],c[i],left[i-1]);
            order.push_back(&x[i]);
            if(mode)order.push_back(&y[i]);
            if(a.stack){
                z[i]=a.stack>0?supply:ground;
                order.push_back(&z[i]);
                if(mode&&a.stack==1)order.push_back(&w[i]);
            }
        }
        for(int i=n;i>=1;i--){
            right[i]=reduce(D[i],c[i+1],right[i+1]);
            pivot[i]=reduce(left[i],c[i+1],right[i+1]);
        }
    }
    void readSlab(istream& f){
        for(Box *b:order){
            for(auto &t:*b){
                t[0]=t[2];
                test(bool(f.read(reinterpret_cast<char*>(&t[1]),16)),"truncated");
                for(I a:t)test(-2*S<a&&a<2*S,"control");
            }
            for(int k=0;k<3;k++)test((*b)[0][k]<=(*b)[1][k],"crossed controls");
        }
        for(int j=0;j<3;j++)x[0][0][j]=x[0][1][j]=min(S,(2*slab+j)*(S/(20*m)));
        box[0]=x[0];
        for(int i=1;i<=n;i++){
            box[i]=x[i];
            if(!mode)continue;
            for(int s:{-1,1}){
                Poly limit;
                for(int k=0;k<3;k++){
                    I b=dot(-s*c[i],x[i-1][s<0][k])+dot(-s*c[i+1],x[i+1][s<0][k]);
                    limit[k]=s*y[i][s>0][k]+D[i].div(b);
                }
                restrictSide(box[i],s,limit);
            }
        }
    }
    void face(int i,int s,const Box &b,Edge value,const char* name){
        auto& f=b[s>0];
        for(int a=0;a<2;a++){
            I gap=2*m*s*(f[a+1]-f[a])-value[a];
            if(gap<=0){
                fprintf(stderr,"stage %d %s sign %d endpoint %d gap %lld\n",i,name,s,a,gap);
                test(false,"non-strict face");
            }
        }
    }
    void verify(){
        bool ramp=slab<10*m;
        Span speed=ramp?Span{p.ramp.l*(S/10000),p.ramp.h*(S/10000)}:Span{S,S};
        for(int s:{-1,1}){
            I input=ramp?s*(S/10):0;
            prefix[0][s>0]={input,input};
        }
        for(int i=1;i<=n;i++)for(int s:{-1,1}){
            Gate g(p,i);
            const Box &u=box[i-1],&v=box[i];
            Edge F=speed.times(g.injection(s,u,v,z[i]));
            suffix[i][s>0]=F;
            prefix[i][s>0]=left[i].solve(plusEdge(F,prefix[i-1][s<0],c[i]));
            if(g.t){
                Box zz{z[i][s>0],z[i][s>0]};
                Edge e=speed.times(g.injection(s,u,v,zz,2));
                face(i,s,z[i],{4*e[0],4*e[1]},"internal");
            }
        }
        for(int i=n;i;i--)for(int s:{-1,1}){
            Edge &f=suffix[i][s>0];
            f=right[i].solve(plusEdge(f,suffix[i+1][s<0],c[i+1]));
        }
        for(int i=1;i<=n;i++)for(int s:{-1,1}){
            Gate g(p,i);int r=s>0;
            Box u=box[i-1],v{x[i][r],x[i][r]};
            Edge pre=prefix[i-1][!r],post=suffix[i+1][!r];
            if(mode&&i>1&&c[i]>=15*(S/1000)){
                Poly bound;
                for(int k=0;k<3;k++){
                    I h=D[i].mul(s*(y[i][r][k]-v[r][k]))+dot(-s*c[i+1],x[i+1][!r][k]);
                    bound[k]=max(s*u[!r][k],up(Wide(h)*S,c[i]));
                }
                if(*max_element(bound.begin(),bound.end())<145*(S/100))restrictSide(u,s,bound);
                if(u!=box[i-1]){
                    Edge f=speed.times(Gate(p,i-1).injection(-s,x[i-2],u,z[i-1]));
                    pre=left[i-1].solve(plusEdge(f,prefix[i-2][r],c[i-1]));
                }
            }
            if(c[i+1]){
                Edge f=speed.times(Gate(p,i+1).injection(-s,v,x[i+1],z[i+1]));
                post=right[i+1].solve(plusEdge(f,suffix[i+2][r],c[i+2]));
            }
            Edge f=speed.times(g.injection(s,u,v,z[i]));
            f=plusEdge(plusEdge(f,pre,c[i]),post,c[i+1]);
            face(i,s,x[i],pivot[i].solve(f),"voltage");
            if(!mode)continue;
            u=box[i-1];v=box[i];
            Box zz=z[i];
            Poly bx,bz,bw,bt;
            for(int k=0;k<3;k++){
                I h=dot(s*c[i],u[r][k])+dot(s*c[i+1],x[i+1][r][k]);
                bx[k]=D[i].div(h)-s*y[i][r][k];
                if(g.t==1){
                    bz[k]=s*S+4*D[i].mul(s*(w[i][r][k]-y[i][r][k]));
                    bt[k]=-s*S+4*D[i].mul(s*(y[i][r][k]-w[i][r][k]));
                    bw[k]=D[i].div(h+up(s*(z[i][r][k]-S),4))-s*w[i][r][k];
                }
            }
            restrictSide(v,-s,bx,true);
            if(g.t==1)restrictSide(zz,s,bz);
            face(i,s,y[i],D[i].solve(speed.times(g.injection(s,u,v,zz))),"charge");
            if(g.t==1){
                zz=z[i];v=box[i];
                restrictSide(zz,-s,bt);restrictSide(v,-s,bw);
                face(i,s,w[i],D[i].solve(speed.times(g.injection(s,u,v,zz,3))),"combined");
            }
        }
    }
    // Return exact numerators in ps over 10000*m*parts. The function of ramp
    // duration changes slope at the trigger, so evaluate both endpoints.
    static constexpr I parts=100000;
    I delay(I tick,int duration){
        I unit=m*parts;
        return tick<10*unit?(tick-5*unit)*duration:(tick-10*unit)*10000+5*unit*duration;
    }
    // Subdivide the boundary slab only. The restriction to [0,t] has
    // controls b0, (1-t)b0+t*b1, b(t).
    Wide at(const Poly& b,I j){
        I a=parts-j;
        return Wide(a)*a*b[0]+2*Wide(a)*j*b[1]+Wide(j)*j*b[2];
    }
    I bisect(const Poly& b,bool first){
        I l=0,h=parts;
        while(h-l>1){
            I mid=(l+h)/2;
            Wide v=at(b,mid)-Wide(S/2)*parts*parts;
            bool good=first?(b[0]<S/2 && (parts-mid)*b[0]+mid*b[1]<parts*(S/2) && v<0):v<=0;
            if(good)l=mid;else h=mid;
        }
        return slab*parts+(first?l:h);
    }
    void run(istream &in){
        I early=-1;
        for(slab=0;slab<1500*m;slab++){
            if(slab%32==0)guard();
            readSlab(in);verify();
            if(early<0 && *max_element(x[n][1].begin(),x[n][1].end())>=S/2)early=bisect(x[n][1],true);
            if(x[n][0][2]>S/2){
                test(early>=0 && in.peek()==EOF && !in.bad(),"trailing bytes or read error");
                I l=min(delay(early,p.ramp.l),delay(early,p.ramp.h));
                I end=bisect(x[n][0],false);
                I h=max(delay(end,p.ramp.l),delay(end,p.ramp.h));
                cout<<"ACCEPT "<<l<<" "<<h<<" / "<<10000*m*parts<<" ps  slabs "<<slab+1<<"\n";return;
            }
        }
        test(false,"no passage");
    }
};
int main(int argc,char** argv){
    require(argc==3,"usage: check path.net proof.cert");
    Net p(argv[1]);ifstream in(argv[2],ios::binary);
    char buf[33];
    require(bool(in.getline(buf,sizeof buf)) && !in.eof(),"missing header");
    string line(buf,size_t(in.gcount()-1));
    istringstream header(line);string version,steps,mode,extra;
    require(bool(header>>version>>steps>>mode)&&!(header>>extra)&&version=="PDP1"&&(mode=="0"||mode=="1"),"header");
    require(line=="PDP1 "+steps+" "+mode,"noncanonical header");
    int m=grid(steps);require(S%(20*m)==0,"input grid");
    string ref=p.str(),copy(ref.size(),' ');
    test(bool(in.read(copy.data(),copy.size()))&&copy==ref,"netlist mismatch");
    Replay proof(p,m,mode=="1");proof.run(in);
}
