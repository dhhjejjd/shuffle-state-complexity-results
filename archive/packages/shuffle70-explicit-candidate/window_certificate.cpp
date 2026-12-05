#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint64_t;
struct Bits {U lo=0,hi=0;};
Bits operator|(Bits a,Bits b){return {a.lo|b.lo,a.hi|b.hi};}
Bits operator&(Bits a,Bits b){return {a.lo&b.lo,a.hi&b.hi};}
int size(Bits x){return std::popcount(x.lo)+std::popcount(x.hi);}
struct Cycle {Bits labels,bad;};
struct Windows {
    static constexpr int width=12;
    const std::array<Bits,70>& col;
    int budget;
    Bits bit[70],witness[70][70][70];
    std::array<U,width+1> passed{};
    std::vector<Cycle> cycles;
    Windows(const std::array<Bits,70>& matrix,int d):col(matrix),budget(d){
        for(int i=0;i<70;++i){
            bit[i]=i<64?Bits{U(1)<<i,0}:Bits{0,U(1)<<(i-64)};
            for(int j=0;j<70;++j)for(int k=0;k<70;++k)
                witness[j][i][k]={col[i].lo&~(col[j].lo|col[k].lo),col[i].hi&~(col[j].hi|col[k].hi)};
        }
    }
    void extend(int first,int second,int prev,int last,int len,int smallest,Bits used,Bits bad){
        ++passed[len];
        if(first==smallest && (len==2 || second<last)){
            Bits all=bad|witness[prev][last][first]|witness[last][first][second];
            if(size(all)<=budget) cycles.push_back({used,all});
        }
        if(len==width)return;
        for(int k=0;k<70;++k){
            if(size(used&bit[k]))continue;
            Bits next=bad|witness[prev][last][k];
            if(size(next)<=budget)extend(first,second,last,k,len+1,std::min(smallest,k),used|bit[k],next);
        }
    }
    void run(){
        for(int a=0;a<70;++a)for(int b=0;b<70;++b)if(a!=b)extend(a,b,a,b,2,std::min(a,b),bit[a]|bit[b],{});
        std::cout<<"budget "<<budget<<", surviving paths by length:";
        for(int i=2;i<=width;++i)std::cout<<" "<<passed[i];
        std::cout<<std::endl;
        if(passed[width])throw std::runtime_error("increase local window width");
        int moved=0;
        for(auto x:cycles){
            Bits possible=x.labels;
            for(auto y:cycles)if(!size(x.labels&y.labels) && size(x.bad|y.bad)<=budget)
                possible=possible|y.labels;
            moved=std::max(moved,size(possible));
        }
        std::cout<<"surviving short cycles "<<cycles.size()<<", moved-label upper bound "<<moved<<std::endl;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int d=std::stoi(argv[2]); if(d<0 || d>18)return 3;
    std::array<Bits,70> r{},c{};std::ifstream f(argv[1]);std::string s;
    for(int i=0;i<70;++i){
        if(!(f>>s)||s.size()!=70)return 4;
        for(int j=0;j<70;++j){
            if(s[j]=='0')continue;if(s[j]!='1')return 5;
            if(j<64)r[i].lo|=U(1)<<j;else r[i].hi|=U(1)<<(j-64);
            if(i<64)c[j].lo|=U(1)<<i;else c[j].hi|=U(1)<<(i-64);
        }
    }
    if(f>>s)return 6;
    for(auto p:{&c,&r}){auto checker=new Windows(*p,d);checker->run();delete checker;}
}
