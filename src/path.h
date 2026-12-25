#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include <charconv>
#include <sys/statvfs.h>
#include <sys/stat.h>
#include <cerrno>
#include <limits>
using namespace std;
constexpr int N=32;
constexpr long long S=1000000000000LL;
void require(bool ok,const char* msg) {
    if (!ok) {fprintf(stderr,"%s\n",msg);exit(1);}
}
// Optional local pause file. Stop a running calculation if it appears.
void guard(){
    const char* pause=getenv("PDP_PAUSE");
    if(pause && *pause){
        struct stat st;
        struct statvfs f;
        require(lstat(pause,&st)<0 && errno==ENOENT && statvfs(".",&f)==0 &&
                f.f_bavail>4900000000ULL/f.f_frsize,"paused or low disk");
    }
}
static_assert(sizeof(long long)==8 && std::numeric_limits<unsigned char>::digits==8);
inline void checkPlatform(){
    const uint16_t word=1;
    require(*reinterpret_cast<const unsigned char*>(&word)==1,"requires little-endian integers");
}
struct Range{int l=0,h=0;};
struct Stage{
    string kind;
    Range load,th[4];
    int c=0; // to predecessor, aF
    int stack=0; // +1 on drive, -1 on opponent
    int count()const{return stack?4:2;}
};
struct Net{
    Range ramp;
    int n=0;
    Stage g[N+2];
    explicit Net(const char* file){
        checkPlatform(); guard();
        ifstream in(file);require(in.good(),"netlist open");
        string line; bool header=false;
        char buf[8194];
        int lines=0;
        while(in.getline(buf,sizeof buf)){
            require(++lines<=4096,"too many input lines");
            line.assign(buf,size_t(in.gcount()-(in.eof()?0:1)));
            require(line.size()<=8192,"line length");
            for(unsigned char c:line)
                require((c>=32 && c<=126) || c=='\t' || c=='\r',"expected ASCII text");
            istringstream t(line.substr(0,line.find('#')));
            string op; if(!(t>>op))continue;
            auto num=[&](int lo,int hi){
                string token;
                require(bool(t>>token),"missing integer");
                const char* a=token.data();
                const char* end=a+token.size();
                if(*a=='+'){
                    ++a;
                    require(a!=end && *a>='0' && *a<='9',"invalid sign");
                }
                int v=0;
                auto parsed=from_chars(a,end,v);
                require(parsed.ec==errc{} && parsed.ptr==end && lo<=v && v<=hi,"invalid integer");
                return v;
            };
            auto range=[&](int lo,int hi){int v=num(lo,hi);return Range{v,num(v,hi)};};
            if(!header){
                require(op=="RAMP","expected RAMP min_fs max_fs");
                ramp=range(1000,30000);header=true;
            }else{
                require(n<N,"too many stages");
                auto &a=g[++n];a.kind=op;
                require(op=="INV"||op=="NAND2"||op=="NOR2","unknown gate");
                if(op!="INV")a.stack=((op=="NAND2")==bool(n%2))?1:-1;
                a.load=range(500,5000);a.c=num(0,1000);
                for(int j=0;j<a.count();j++)a.th[j]=range(-100,100);
            }
            string tmp; require(!(t>>tmp),"extra text");
        }
        require(n>0 && in.eof() && !in.bad() && in.gcount()==0,"empty or unreadable netlist");
        for(int i=1;i<=n;i++)require(g[i].load.l>g[i].c+g[i+1].c,"load must exceed sum of couplings");
    }
    // Certificate identity is the complete canonical text.
    string str()const{
        ostringstream b;b<<"RAMP "<<ramp.l<<" "<<ramp.h<<"\n";
        for(int i=1;i<=n;i++){
            const Stage &a=g[i];
            b<<a.kind<<" "<<a.load.l<<" "<<a.load.h<<" "<<a.c;
            for(int j=0;j<a.count();j++)b<<" "<<a.th[j].l<<" "<<a.th[j].h;
            b<<"\n";
        }
        return b.str();
    }
};
int grid(const string &w){
    for(int m:{5,10,16,20,25,32,40,50,64,80,100,125,160,200,250,400,500})
        if(w==to_string(m))return m;
    require(false,"unsupported steps/ps");return 0;
}
