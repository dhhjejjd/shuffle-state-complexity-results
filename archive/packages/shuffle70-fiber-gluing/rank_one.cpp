#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using U=std::uint64_t;
struct Row{U lo=0,hi=0;};
Row operator&(Row a,Row b){return {a.lo&b.lo,a.hi&b.hi};}
int count(Row x){return std::popcount(x.lo)+std::popcount(x.hi);}
struct Triple{int a,b,c; Row labels;};
U pack(std::initializer_list<int> xs){U z=0;for(int x:xs)z=64*z+x;return z;}
void axis(const std::array<Row,70>& r){
    std::array<std::array<Row,70>,70> inter;
    int g[70][70];Row singleton[70];
    for(int i=0;i<70;i++){
        if(count(r[i])!=33)throw std::runtime_error("regularity");
        if(i<64)singleton[i].lo=U(1)<<i; else singleton[i].hi=U(1)<<(i-64);
        for(int j=0;j<70;++j)g[i][j]=count(inter[i][j]=r[i]&r[j]);
    }
    std::unordered_map<U,std::vector<Triple>> bytype;
    for(int i=0;i<70;++i)for(int j=0;j<70;++j)if(j!=i)for(int k=0;k<70;++k)if(k!=i && k!=j){
        auto key=pack({g[i][j],g[i][k],g[j][k],count(inter[i][j]&r[k])});
        Row mask{singleton[i].lo|singleton[j].lo|singleton[k].lo,singleton[i].hi|singleton[j].hi|singleton[k].hi};
        bytype[key].push_back({i,j,k,mask});
    }
    auto signature=[&](Triple t,int s){
        auto [i,j,k,mask]=t;
        return pack({g[i][s],g[j][s],g[k][s],count(inter[i][j]&r[s]),count(inter[i][k]&r[s]),
                     count(inter[j][k]&r[s]),count(inter[i][j]&inter[k][s])});
    };
    unsigned max_extra=0, max_colors=0;
    for(auto &[key,ts]:bytype){
        std::unordered_map<U,std::vector<std::pair<int,int>>> occurrences;
        std::vector<std::vector<std::pair<U,int>>> signatures(ts.size());
        for(int w=0;w<int(ts.size());++w){
            auto t=ts[w];std::vector<U> sig;
            for(int s=0;s<70;++s)if(s!=t.a && s!=t.b && s!=t.c) sig.push_back(signature(t,s));
            std::sort(sig.begin(),sig.end());
            for(unsigned i=0;i<sig.size();){
                unsigned j=i+1;while(j<sig.size() && sig[j]==sig[i])++j;
                occurrences[sig[i]].push_back({w,int(j-i)});
                signatures[w].push_back({sig[i],int(j-i)});i=j;
            }
        }
        for(int w=0;w<int(ts.size());++w){
            Triple t=ts[w];if(!(t.a<t.b && t.b<t.c))continue;
            // The anchors all avoid one input q of the double fiber.
            // Bits of m record which anchors contain its other input p.
            for(int m=0;m<8;++m){
            auto active=[&](int mask){return (m&mask)==mask;};
            U shift=pack({active(1),active(2),active(4),active(3),active(5),active(6),active(7)});
            std::vector<unsigned> common(ts.size());
            for(auto [s,mult]:signatures[w]){
                for(auto [v,k]:occurrences.at(s))common[v]+=std::min(mult,k);
                if(shift){
                    auto it=occurrences.find(s+shift);
                    if(it!=occurrences.end())for(auto [v,k]:it->second)common[v]+=std::min(mult,k);
                }
            }
            for(unsigned v=0;v<ts.size();++v)if(common[v]>max_colors && !count(t.labels&ts[v].labels)){
                max_extra=std::max(max_extra,common[v]);
                Triple t2=ts[v];Row forbidden{t.labels.lo|t2.labels.lo,t.labels.hi|t2.labels.hi};
                std::vector<std::pair<int,int>> pairs;
                std::unordered_map<U,std::vector<int>> left;
                for(int a=0;a<70;++a)if(!count(forbidden&singleton[a])){
                    auto key=signature(t,a);
                    left[key].push_back(a);
                    if(shift)left[key+shift].push_back(a);
                }
                for(int b=0;b<70;++b)if(!count(forbidden&singleton[b])){
                    auto it=left.find(signature(t2,b));if(it==left.end())continue;
                    for(int a:it->second)if(a!=b)pairs.push_back({a,b});
                }
                // A proper coloring bounds the number of simultaneously possible pairs.
                std::vector<std::vector<std::pair<int,int>>> colors;
                auto compatible=[&](int a,int b,int c,int d){
                    if(a==c||b==d||a==d||b==c)return false;
                    Row x=inter[a][c],y=inter[b][d];
                    int delta=count(y)-count(x);
                    if(delta<0 || delta>1)return false;
                    // For nonempty anchor subsets, every intersection gain
                    // is one common bit times 1_{subset contained in m}.
                    int u[]={t.a,t.b,t.c},z[]={t2.a,t2.b,t2.c};
                    int gain[8]={};
                    for(int i=0;i<3;++i){
                        gain[1<<i]=count(y&r[z[i]])-count(x&r[u[i]]);
                        for(int j=0;j<i;++j)gain[(1<<i)|(1<<j)]=count(y&inter[z[i]][z[j]])-count(x&inter[u[i]][u[j]]);
                    }
                    gain[7]=count(y&inter[t2.a][t2.b]&r[t2.c])-count(x&inter[t.a][t.b]&r[t.c]);
                    bool zero=true, unit=true;
                    for(int mask=1;mask<8;++mask){
                        zero=zero && gain[mask]==0;
                        unit=unit && gain[mask]==int(active(mask));
                    }
                    return zero||unit;
                };
                for(auto [a,b]:pairs){
                    unsigned idx=0;
                    for(;idx<colors.size();++idx){
                        bool fits=true;for(auto [c,d]:colors[idx])if(compatible(a,b,c,d)){fits=false;break;}
                        if(fits)break;
                    }
                    if(idx==colors.size())colors.emplace_back();
                    colors[idx].push_back({a,b});
                }
                max_colors=std::max(max_colors,unsigned(colors.size()));
            }}
        }
    }
    std::cout<<"Extension upper count: "<<max_extra<<", row-family bound: "<<3+max_extra<<", one-defect coloring bound: "<<3+max_colors<<std::endl;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::array<Row,70> r{},c{};std::ifstream f(argv[1]);std::string s;
    for(int i=0;i<70;++i){
        if(!(f>>s) || s.size()!=70)return 3;
        for(int j=0;j<70;++j){if(s[j]=='0')continue;if(s[j]!='1')return 4;
            if(j<64)r[i].lo|=U(1)<<j;else r[i].hi|=U(1)<<(j-64);
            if(i<64)c[j].lo|=U(1)<<i;else c[j].hi|=U(1)<<(i-64);
        }
    }
    if(f>>s)return 5;
    axis(r);axis(c);
}
