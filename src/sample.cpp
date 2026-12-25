// Unverified numerical experiment. Wire by physical gate type, independent of
// the progress-polarity flag. Every sample is a constant parameter vector.
#include "path.h"
#include <array>
#include <random>
#include <iostream>
#include <iomanip>
using Parameters = array<double,5*N+1>;
using State = array<double,2*N+2>;

struct Experiment {
    const Net &p;
    int n, dim=0, base[N+1]{};
    bool invert[5*N+1]{};
    Range range[5*N+1]{};
    double ratio[N+1]{}, invCap[N+1]{}, link[N+1]{}, threshold[N+1][4]{};
    explicit Experiment(const Net &net):p(net),n(p.n){
        range[dim++]=net.ramp;
        for(int i=1;i<=n;++i){
            const auto &g=p.g[i];
            base[i]=dim;
            range[dim++]=g.load;
            link[i]=g.c/1000.;
            for(int j=0;j<g.count();++j){
                bool nSeries=g.kind=="NAND2";
                bool nDrive=i%2;
                invert[dim]=j==1 || (j==2 && nSeries!=nDrive) || (j==3 && nSeries==nDrive);
                range[dim++]=g.th[j];
            }
        }
    }
    // Physical current into the output terminal from the other terminal.
    static double channel(bool nMos,double gate,double output,double other,double th){
        const double pol=nMos?1.:-1.;
        const double a=max(0.,pol*(gate-output)-th), b=max(0.,pol*(gate-other)-th);
        return (nMos?.56:-.42)*(a*a-b*b);
    }
    void velocity(const State &v,State &d,double input,double slope){
        d[0]=slope;
        for(int i=1;i<=n;i++){
            const double gate=i==1?input:v[i-1];
            const auto &g=p.g[i];
            auto h=threshold[i];
            const bool nand=g.kind=="NAND2",nor=g.kind=="NOR2";
            double sink=channel(true,gate,v[i],nand?v[n+i]:0.,h[i%2?0:1]);
            double source=channel(false,gate,v[i],nor?v[n+i]:1.,h[i%2?1:0]);
            double total=sink+source;
            d[n+i]=0;
            if(nand || nor){
                const double side=nand?1:0;
                const double fixed=channel(nand,side,v[n+i],1-side,h[2]);
                d[n+i]=4*(fixed-(nand?sink:source));
                total+=channel(nor,side,v[i],side,h[3]);
            }
            d[i]=(total+link[i]*d[i-1])*invCap[i];
        }
        for(int i=n-1;i>0;--i)d[i]+=ratio[i]*d[i+1];
    }
    double delay(const Parameters &a,int m){
        auto value=[&](int i){
            return (range[i].l+a[i]*(range[i].h-range[i].l))/1000.;
        };
        State v{},work{},f[4]{};
        const double T=value(0);
        for(int i=1;i<=n;++i){
            v[i]=i%2; v[n+i]=(p.g[i].kind=="NOR2");
            if(i>1)ratio[i-1]=link[i]*invCap[i-1];
            invCap[i]=1/(value(base[i])-link[i]*ratio[i-1]);
            for(int j=0;j<p.g[i].count();j++)threshold[i][j]=.35+value(base[i]+1+j);
        }
        const int ramp=int(ceil(T*m));
        for(int k=0;k<1500*m;++k){
            const bool rising=k<ramp;
            const double h=rising?T/ramp:1./m;
            const double g=rising?double(k)/ramp:1;
            const double slope=rising?1/T:0;
            velocity(v,f[0],g,slope);
            for(int j=1;j<=3;++j){
                const double dt=j==3?h:h/2;
                for(int i=1;i<=2*n;++i)work[i]=v[i]+dt*f[j-1][i];
                velocity(work,f[j],g+slope*dt,slope);
            }
            const double old=v[n];
            for(int i=1;i<=2*n;++i)v[i]+=h*((f[0][i]+f[3][i])+2*(f[1][i]+f[2][i]))/6;
            if(n%2?v[n]<=.5:v[n]>=.5){
                return (rising?k*h:T+(k-ramp)*h)+h*(.5-old)/(v[n]-old)-T/2;
            }
        }
        require(false,"no numerical crossing");
        return 0;
    }
    Parameters corner(bool high,bool opposed){
        Parameters a{};
        for(int j=0;j<dim;++j)a[j]=high^(opposed&&invert[j]);
        return a;
    }
    Parameters search(int sign){
        Parameters result{};
        double best=-1e9;
        for(int init=0;init<3;init++){
            auto a=corner(sign>0,init==1);
            if(init==2)for(int j=0;j<dim;++j)a[j]=(17*j+3)%7<3;
            double score=sign*delay(a,12);
            for(int iter=0;iter<5;iter++){
                guard();
                bool changed=false;
                for(int j=0;j<dim;j++)if(range[j].h>range[j].l){
                    a[j]=1-a[j];
                    double trial=sign*delay(a,12);
                    if(trial>score+1e-8){
                        score=trial;
                        changed=true;
                    }else a[j]=1-a[j];
                }
                if(!changed)break;
            }
            if(score>best){result=a;best=score;}
        }
        return result;
    }
    void show(const char *name,const Parameters &a){
        cout<<name;
        for(int m:{10,40,100})cout<<" "<<delay(a,m);
        cout<<" ";
        for(int i=0;i<dim;i++)cout<<int(a[i]);
        cout<<"\n";
    }
    void sample(int seed){
        mt19937 rng(seed);
        Parameters a{},winner{},endpoint{},vertex{};
        double coarse=-1e9,best=-1e9,delta=0,b10=0,b100=0,extreme=-1e9;
        int id=-1,id6=-1;
        for(int i=0;i<1000;i++){
            if(i%16==0)guard();
            for(int j=0;j<dim;j++){
                auto word=rng();
                a[j]=ldexp(double(word),-32);
                endpoint[j]=a[j]>=.5;
            }
            double x=delay(a,6),y=delay(a,12),z=delay(endpoint,12);
            if(x>coarse){id6=i;coarse=x;}
            if(y>best){id=i;best=y;winner=a;}
            if(z>extreme){vertex=endpoint;extreme=z;}
            delta=max(delta,abs(x-y));
            if(i==9)b10=delay(winner,100);
            if(i==99)b100=delay(winner,100);
        }
        cout<<"MC "<<coarse<<" "<<best<<" "<<delay(winner,100)<<" "<<id<<" "<<id6<<" "<<delta
            <<" "<<b10<<" "<<b100<<" "<<delay(vertex,100)<<"\n";
    }
};
int main(int argc,char **argv){
    require(argc==3,"usage: sample file.net seed (0 omits random sampling)");
    Net p(argv[1]);
    Experiment ex(p);
    cout<<setprecision(14);
    ex.show("SS",ex.corner(true,false));
    ex.show("FF",ex.corner(false,false));
    ex.show("orderedFast",ex.corner(false,true));
    ex.show("orderedSlow",ex.corner(true,true));
    ex.show("fast",ex.search(-1));
    ex.show("slow",ex.search(1));
    int seed=stoi(argv[2]);
    if(seed)ex.sample(seed);
}
