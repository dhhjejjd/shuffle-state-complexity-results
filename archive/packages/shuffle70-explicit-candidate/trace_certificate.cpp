#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using U = std::uint64_t;
using Mask = std::uint32_t;
using Table = std::array<std::array<int,70>,70>;
std::array<U,71> W, V;
struct Sig { Mask set; int active; U row, gram; };
struct Block {
    const Table &K, &G;
    std::vector<int> cols;
    std::array<Mask,70> rows{};
    std::vector<U> incident;
    std::vector<std::vector<U>> pair;
    U total=0;
    Block(const Table &m, const Table &g,int a,int x): K(m),G(g) {
        for(int j=0;j<70;++j) if(K[a][j] && !K[x][j]) cols.push_back(j);
        if(cols.size()>=31) throw std::runtime_error("mask width");
        for(int r=0;r<70;++r) for(unsigned i=0;i<cols.size();++i)
            if(K[r][cols[i]]) rows[r] |= Mask(1)<<i;
        incident.resize(cols.size());
        pair.assign(cols.size(),std::vector<U>(cols.size()));
        for(unsigned i=0;i<cols.size();++i) for(unsigned j=0;j<i;++j){
            U z=V[G[cols[i]][cols[j]]];
            pair[i][j]=pair[j][i]=z; incident[i]+=z; incident[j]+=z; total+=z;
        }
    }
    void visit(int start,int to_drop,Mask set,U gram,std::vector<Sig>& result) const {
        if(!to_drop){
            int active=0; U sum=0;
            for(auto r:rows){int w=std::popcount(r&set);active+=(w!=0);sum+=W[w];}
            result.push_back({set,active,sum,gram});return;
        }
        for(int i=start;i+to_drop<=int(cols.size());++i){
            U loss=incident[i];
            Mask gone=((Mask(1)<<cols.size())-1)^set;
            while(gone){int j=std::countr_zero(gone);gone&=gone-1;loss-=pair[i][j];}
            visit(i+1,to_drop-1,set^(Mask(1)<<i),gram-loss,result);
        }
    }
    auto deck(int drop) const {
        std::vector<Sig> v;
        visit(0,drop,(Mask(1)<<cols.size())-1,total,v);return v;
    }
    // Sorted column signatures; p,q optionally denote the two rows merged.
    auto detail(Mask m,int p=-1,int q=-1) const {
        std::vector<std::array<U,2>> v;
        for(unsigned i=0;i<cols.size();++i) if(m>>i&1){
            U degrees=0,pairs=0;
            for(int r=0;r<70;++r) if(r!=p && r!=q && (rows[r]>>i&1))
                degrees+=W[std::popcount(rows[r]&m)];
            if(p>=0 && ((rows[p]|rows[q])>>i&1)) degrees+=W[std::popcount((rows[p]|rows[q])&m)];
            for(unsigned j=0;j<cols.size();++j) if(i!=j && (m>>j&1)){
                int g=G[cols[i]][cols[j]];
                if(p>=0) g+=int(((rows[p]>>i)&(rows[q]>>j)&1) + ((rows[q]>>i)&(rows[p]>>j)&1));
                pairs+=V[g];
            }
            v.push_back({degrees,pairs});
        }
        std::sort(v.begin(),v.end());return v;
    }
};
void check(const Block& src,const Block& dst,const std::vector<Sig>& A,const std::vector<Sig>& B){
    std::unordered_multimap<U,const Sig*> byrow;
    for(auto &x:A)byrow.emplace(x.row,&x);
    int maxactive=0;
    for(auto &x:A)maxactive=std::max(maxactive,x.active);
    for(auto &y:B){
        auto [i,end]=byrow.equal_range(y.row);
        for(;i!=end;++i){
            auto &x=*i->second;
            if(x.active==y.active && x.gram==y.gram && src.detail(x.set)==dst.detail(y.set))
                throw std::runtime_error("unresolved bijective restriction");
        }
        if(y.active>=maxactive) continue;
        // Try every positive size of the two pieces of a target trace.
        Mask sizes=0;
        for(auto r:dst.rows)sizes|=Mask(1)<<std::popcount(r&y.set);
        for(int k=2;k<=int(dst.cols.size());++k) if(sizes>>k&1)
          for(int a=1;2*a<=k;++a){
            U needed=y.row+W[a]+W[k-a]-W[k]-W[0];
            auto [pos,stop]=byrow.equal_range(needed);
            for(;pos!=stop;++pos){
                auto &x=*pos->second;
                if(x.active!=y.active+1)continue;
                for(int p=0;p<70;++p) if(std::popcount(src.rows[p]&x.set)==a)
                  for(int q=0;q<70;++q) if(p!=q && std::popcount(src.rows[q]&x.set)==k-a
                       && !(src.rows[p]&src.rows[q]&x.set)){
                    if(src.detail(x.set,p,q)==dst.detail(y.set))
                        throw std::runtime_error("unresolved merged restriction");
                  }
            }
        }
    }
}
void axis(const Table& K,int drop) {
    Table gram{};
    for(int i=0;i<70;++i)for(int j=0;j<70;++j)for(int r=0;r<70;++r)gram[i][j]+=K[r][i]*K[r][j];
    U minors=0;
    for(int a=0;a<70;++a)for(int x=0;x<a;++x){
        Block P(K,gram,a,x),Q(K,gram,x,a);
        if(P.cols.size()!=Q.cols.size() || P.cols.size()<=unsigned(drop)) throw std::runtime_error("unequal differences");
        auto A=P.deck(drop),B=Q.deck(drop);
        check(P,Q,A,B); check(Q,P,B,A);minors+=A.size()+B.size();
    }
    std::cout<<"2415 unordered anchor pairs, "<<minors<<" restrictions certified"<<std::endl;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    W[0]=V[0]=1;
    for(int i=1;i<=70;++i){W[i]=W[i-1]*1000003;V[i]=V[i-1]*1000033;}
    std::ifstream f(argv[1]); Table K{},T{};std::string line;
    for(int i=0;i<70;++i){
        if(!(f>>line) || line.size()!=70)return 3;
        for(int j=0;j<70;++j){
            if(line[j]!='0' && line[j]!='1')return 4;
            T[j][i]=K[i][j]=line[j]-'0';
        }
    }
    if(f>>line)return 5;
    int d=std::stoi(argv[2]);if(d<0 || d>5)return 6;
    axis(K,d);axis(T,d);
}
