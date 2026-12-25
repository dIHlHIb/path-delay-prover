// Floating proposal only. Nothing here is trusted by check.cpp.
#include "path.h"
struct Curve {
    double x[3]{};
    double& operator[](int k){return x[k];}
};
struct Band { Curve b[2]; Curve& operator[](int r){return b[r];} };
struct Pair {
    double x[2]{};
    double& operator[](int k){return x[k];}
};
Pair add(Pair a,double c,Pair b){
    return {a[0]+c*b[0],a[1]+c*b[1]};
}
struct Interval {
    double lo,hi;
    double extremum(double x)const{return x*(x>0?hi:lo);}
    double divide(double x)const{return x/(x>0?lo:hi);}
};
Pair divby(Pair a,Interval d){return {d.divide(a[0]),d.divide(a[1])};}
Pair mult(Pair a,Interval d){return {d.extremum(a[0]),d.extremum(a[1])};}
Band rail(double v){
    Curve q{v,v,v};return {q,q};
}
double sq(double x){return x>0?x*x:0;}
// Upper bound on sign * injection at p. g and q are gate and other diffusion.
Pair fet(int sign,int pol,int k,Range offset,Band &g,Band &p,Band &q,Pair *ends=nullptr){
    Curve x=p[sign<0],y=q[sign>0];
    double result[2],h=0;
    for(int a=0;a<2;a++){
        Curve w=a?x:y;
        double top=0,bend=0,span=0;
        for(int r=0;r<2;r++){
            double A=g[r][0]+w[0],B=g[r][1]+w[1],C=g[r][2]+w[2];
            top=max(top,pol>0?max({A,B,C})-1:1-min({A,B,C}));
            bend=max(bend,fabs(A+C-2*B));span=max(span,fabs(A-C));
        }
        top-=.35+.001*offset.l;
        if(top>0){
            h+=.5*top*bend;
            if((a?1:-1)*sign*pol>0)h+=min(.25*span*span,top*top);
        }
    }
    for(int j=0;j<=2;j+=2){
        bool high=sign*pol*(y[j]-x[j])>=0;
        double a=pol*(g[high][j]-1)-.35-.001*((high==(pol>0))?offset.l:offset.h);
        double val=k*.01*sign*pol*(sq(a+pol*y[j])-sq(a+pol*x[j]));
        if(ends)(*ends)[j/2]=val;
        result[j/2]=val+k*.01*h;
    }
    return {result[0],result[1]};
}
struct Builder{
    const Net &net;
    int n,m,mode;
    double c[N+2]{};
    Interval left[N+2]{},right[N+2]{},diag[N+2]{},speed;
    Band x[N+2],y[N+2],z[N+2],w[N+2];
    Pair rate[4][N+2][2],base[N+2][2],L[N+2][2],R[N+2][2];
    Band one=rail(1),zero=rail(0);
    Builder(const Net &p,int m,int mode):net(p),n(p.n),m(m),mode(mode){
        for(int i=1;i<=n;i++){
            c[i]=.001*p.g[i].c;
            double a=i==1?0:c[i]*c[i];
            left[i]={.001*p.g[i].load.l-(i==1?0:a/left[i-1].lo),.001*p.g[i].load.h-(i==1?0:a/left[i-1].hi)};
            if(p.g[i].stack==1)z[i]=one;
        }
        for(int i=n;i>=1;i--){
            double b=c[i+1]*c[i+1];
            double l=i==n?0:b/right[i+1].lo,h=i==n?0:b/right[i+1].hi;
            right[i]={.001*p.g[i].load.l-l,.001*p.g[i].load.h-h};
            diag[i]={left[i].lo-l,left[i].hi-h};
        }
    }
    Pair flux(int i,int s,Band &u,Band &v,bool inner=false){
        auto &a=net.g[i];int k=i%2?56:42,t=a.stack;
        if(inner){
            int ix=t>0?0:1;
            Band face{z[i][s>0],z[i][s>0]};
            Pair j=fet(-s,t,t>0?k:98-k,a.th[ix],u,v,face);
            Band &on=t>0?one:zero;
            return add(j,1,fet(s,t,t>0?k:98-k,a.th[2],on,face,on));
        }
        Band &d=t==1?z[i]:one,&o=t==-1?z[i]:zero;
        Pair da,ob;
        Pair j=fet(s,1,k,a.th[0],u,v,d,&da);
        j=add(j,1,fet(s,-1,98-k,a.th[1],u,v,o,&ob));
        for(int r=0;r<2;r++){
            int l=2*r;
            double p=v[s<0][l],q=d[s>0][l],b=o[s>0][l];
            double lo=u[0][l],hi=u[1][l];
            if((q-p)*(b-p)<=0)continue;
            double ad=.35+.001*(s*(q-p)>0?a.th[0].l:a.th[0].h);
            double ao=.35+.001*(s*(b-p)>0?a.th[1].l:a.th[1].h);
            double best=-1.e9;
            constexpr int tiles=16;
            for(int w=0;w<tiles;w++){
                double l=lo+(hi-lo)*w/tiles,h=lo+(hi-lo)*(w+1)/tiles;
                double A=(s*(q-p)>0?h:l)-1-ad,B=1-(s*(b-p)>0?l:h)-ao;
                best=max(best,s*.01*(k*(sq(A+q)-sq(A+p))+(98-k)*(sq(B-p)-sq(B-b))));
            }
            j[r]+=best-da[r]-ob[r];
        }
        if(t)j=add(j,1,fet(s,-t,t==1?98-k:k,a.th[3],t==1?one:zero,v,t==1?zero:one));
        return j;
    }
    void slopes(int step){
        bool ramp=step<10*m;
        speed=ramp?Interval{net.ramp.l*.0001,net.ramp.h*.0001}:Interval{1,1};
        // Reuse the row-charge constraints even away from a charge face.
        Band bb[N+2]{};
        for(int i=0;i<=n;i++)bb[i]=x[i];
        if(mode)for(int i=1;i<=n;i++)for(int r=0;r<2;r++){
            Interval d{net.g[i].load.l*.001,net.g[i].load.h*.001};
            int s=2*r-1; Curve b;
            for(int j=0;j<3;j++)
                b[j]=max(s*x[i][1-r][j],s*y[i][r][j]+d.divide(-s*(c[i]*x[i-1][1-r][j]+c[i+1]*x[i+1][1-r][j])));
            if(b[0]<s*x[i][r][0])for(int j=0;j<3;j++)bb[i][r][j]=s*b[j];
            if(r)for(int j=0;j<3;j++)bb[i][1][j]=max(bb[i][1][j],bb[i][0][j]);
        }
        for(int r=0;r<2;r++)L[0][r]={(2*r-1)*(ramp?.1:0),(2*r-1)*(ramp?.1:0)};
        for(int i=1;i<=n;i++)for(int r=0;r<2;r++){
            Pair f=base[i][r]=mult(flux(i,2*r-1,bb[i-1],bb[i]),speed);
            L[i][r]=divby(add(f,c[i],L[i-1][1-r]),left[i]);
            if(net.g[i].stack)rate[2][i][r]=mult(flux(i,2*r-1,bb[i-1],bb[i],true),{4*speed.lo,4*speed.hi});
        }
        for(int i=n;i;i--)for(int r=0;r<2;r++)
            R[i][r]=divby(add(base[i][r],c[i+1],R[i+1][1-r]),right[i]);
        for(int i=1;i<=n;i++)for(int r=0;r<2;r++)for(int a=0;a<=mode;a++){
            Band u=bb[i-1],v=a?bb[i]:x[i];
            int s=2*r-1;
            bool changed=false;
            Interval d{net.g[i].load.l*.001,net.g[i].load.h*.001};
            if(a){
                // y = normalized row charge. On a driving stack,
                // w = y + .25*(z-1)/load cancels the series switch.
                Band saved=z[i];
                bool drive=net.g[i].stack==1;
                Curve trial;
                for(int j=0;j<3;j++){
                    double b=y[i][r][j]-s*d.divide(s*(c[i]*u[r][j]+c[i+1]*x[i+1][r][j]));
                    v[1-r][j]=s*min(s*b,s*v[r][j]);
                    if(drive){
                        trial[j]=min(s*z[i][r][j],s-4*d.extremum(s*(y[i][r][j]-w[i][r][j])));
                    }
                }
                if(drive){
                    Curve zmax;
                    for(int j=0;j<3;j++)zmax[j]=max(s*z[i][1-r][j],s+4*d.extremum(s*(w[i][r][j]-y[i][r][j])));
                    if(zmax[0]<s*z[i][r][0])for(int j=0;j<3;j++)z[i][r][j]=s*zmax[j];
                }
                rate[1][i][r]=divby(mult(flux(i,s,u,v),speed),d);
                z[i]=saved;
                if(drive){
                    Band zz=z[i];v=bb[i];
                    Curve trialX;
                    for(int j=0;j<3;j++){
                        zz[1-r][j]=s*trial[j];
                        double term=c[i]*u[r][j]+c[i+1]*x[i+1][r][j]+.25*(saved[r][j]-1);
                        trialX[j]=min(s*v[r][j],s*w[i][r][j]-d.divide(s*term));
                    }
                    if(trialX[0]>s*v[1-r][0])for(int j=0;j<3;j++)v[1-r][j]=s*trialX[j];
                    if(trial[0]<=s*saved[1-r][0])zz=saved;
                    auto &a=net.g[i];
                    int k=i%2?56:42;
                    Pair h=fet(s,1,k,a.th[2],one,zz,one);
                    h=add(h,1,fet(s,-1,98-k,a.th[1],u,v,zero));
                    h=add(h,1,fet(s,-1,98-k,a.th[3],one,v,zero));
                    rate[3][i][r]=divby(mult(h,speed),d);
                }
                continue;
            }else{
                v[1-r]=v[r];
                if(mode&&c[i]>=.015&&i>1){
                    Interval d{net.g[i].load.l*.001,net.g[i].load.h*.001};
                    Curve w;
                    for(int j=0;j<3;j++)w[j]=max(s*u[1-r][j],(d.extremum(s*(y[i][r][j]-v[r][j]))-s*c[i+1]*x[i+1][1-r][j])/c[i]);
                    if(w[0]<s*u[r][0]&&max({w[0],w[1],w[2]})<1.45){
                        changed=true;for(int j=0;j<3;j++)u[r][j]=s*w[j];
                    }
                }
            }
            Pair h=mult(flux(i,s,u,v),speed);

            if(c[i+1]){
                Pair f=mult(flux(i+1,-s,v,x[i+1]),speed);
                h=add(h,c[i+1],divby(add(f,c[i+2],R[i+2][r]),right[i+1]));
            }
            if(c[i]){
                Pair t=L[i-1][1-r];
                if(changed){
                    Pair f=mult(flux(i-1,-s,x[i-2],u),speed);
                    t=divby(add(f,c[i-1],L[i-2][r]),left[i-1]);
                }
                h=add(h,c[i],t);
            }
            rate[0][i][r]=divby(h,diag[i]);
        }
    }
    void run(FILE *out){
        fprintf(out,"PDP1 %d %d\n%s",m,mode,net.str().c_str());
        Curve *rows[8*N];Pair *rhs[8*N];int count=0;
        for(int i=1;i<=n;i++)for(int a=0;a<=3;a++)if(!a||(a==1?mode:a==2?net.g[i].stack!=0:mode&&net.g[i].stack==1))
            for(int r=0;r<2;r++){
                rows[count]=&(a==0?x[i]:a==1?y[i]:a==2?z[i]:w[i])[r];rhs[count++]=&rate[a][i][r];
            }
        int early=-1;
        for(int k=0;k<1500*m;k++){
            if(k%32==0)guard();
            for(int j=0;j<3;j++)x[0][0][j]=x[0][1][j]=min(1.,(k+j*.5)/(10*m));
            for(int l=0;l<count;l++){auto &v=*rows[l];v[0]=v[1]=v[2];}
            long long raw[16*N];
            // Iterate the two end tangents, damping stiff cases.
            for(int rep=0;rep<50;rep++){
                slopes(k);
                bool ok=rep>=2;
                for(int l=0;l<count;l++){
                    Curve &v=*rows[l];Pair &f=*rhs[l];int s=l%2?1:-1;
                    for(int j=0;j<2;j++){
                        double b=(v[j+1]-v[j])*(s*2*m)-f[j];
                        if(!(b>=1.e-9&&b<=6.e-8)){ok=false;if(rep==49)fprintf(stderr,"res %d %d %.8g %.8g %.8g\n",l,j,v[j+1],f[j],b);}
                        if(!isfinite(b)||fabs(v[j+1])>=2){
                            fprintf(stderr,"unresolved band slab %d row %d\n",k,l);exit(2);
                        }
                    }
                }
                if(ok)break;
                if(rep==49){fprintf(stderr,"no convergence slab %d, refine grid\n",k);exit(2);}
                for(int l=0;l<count;l++){
                    Curve &v=*rows[l];Pair &f=*rhs[l];int s=l%2?1:-1;
                    for(int j=0;j<2;j++){
                        double w=v[j]+s*(f[j]+2.e-8)/(2*m);
                        if(rep>=10)w=.5*(w+v[j+1]);
                        if(!isfinite(w)||fabs(w)>=2){fprintf(stderr,"escape %d %d\n",k,l);exit(2);}
                        raw[2*l+j]=llround(S*w);v[j+1]=raw[2*l+j]/double(S);
                    }
                }
            }
            require(16LL*(k+1)*count<=64000000,"certificate size limit");
            require(fwrite(raw,16,count,out)==size_t(count),"write");
            for(double v:x[n][1].x)if(early<0&&v>=.5)early=k;
            if(x[n][0][2]>.5){
                require(fclose(out)==0,"close");
                printf("proposal %d %d / %d\n",early,k+1,m);return;
            }
        }
        require(false,"no crossing");
    }
};
int main(int argc,char **argv){
    require(argc==5,"usage: propose path.net steps_per_ps voltage|pair out.cert");
    Net p(argv[1]);string mode=argv[3];
    require(mode=="pair"||mode=="voltage","unknown mode");
    Builder b(p,grid(argv[2]),mode=="pair");
    FILE *f=fopen(argv[4],"wbx");require(f,"output open");b.run(f);
}
