#include <string>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using U=std::uint64_t;
struct Mask{U a=0,b=0;};
Mask operator&(Mask x,Mask y){return {x.a&y.a,x.b&y.b};}
Mask operator|(Mask x,Mask y){return {x.a|y.a,x.b|y.b};}
int size(Mask x){return std::popcount(x.a)+std::popcount(x.b);}
Mask bit(int j){return j<64?Mask{U(1)<<j,0}:Mask{0,U(1)<<(j-64)};}
struct Checker{
 Mask col[70]{},zero[70]{},all{~U(0),63};
 int want;
 U families=0;
 bool possible(Mask H){
    int a[3]{},r[3]{},z[3]{};
    auto test=[&](int n){
        int hist[8]{};Mask parts[8]{H};
        for(int j=0;j<n;++j)for(int k=0;k<(1<<j);++k){
            parts[k+(1<<j)]=parts[k]&col[a[j]];
            parts[k]=parts[k]&zero[a[j]];
        }
        for(int b=0;b<(1<<n);++b)hist[b]=size(parts[b]);
        auto rec=[&](auto&& self,int j,int cost)->bool{
          if(j!=n){for(z[j]=0;z[j]<r[j];++z[j])if(!self(self,j+1,cost+z[j]))return false;return true;}
          if(cost==0)return true;
          int den=1,num=0;for(int s=0;s<n;++s)den*=r[s];
          for(int b=0;b<(1<<n);++b){int v=hist[b];for(int s=0;s<n;++s)v*=r[s]-((b>>s&1)?z[s]:0);num+=v;}
          return num<=den*(cost==1?8:5);
        };
        return rec(rec,0,0);
    };
    for(int n=1;n<=3;++n){
       r[0]=5-n;r[1]=2;r[2]=2;
       auto place=[&](auto&& self,int i)->bool{
           if(i==n)return test(n);
           for(int b=(i&&r[i]==r[i-1]?a[i-1]+1:0);b<70;++b){
              if(std::find(a,a+i,b)!=a+i)continue;
              if(size(col[b]&H)<r[i]*(want-8))continue;
              a[i]=b;if(self(self,i+1))return true;
           }
           return false;
       };
       if(place(place,0))return true;
    }
    return false;
 }
 bool run(){
   for(int a=0;a<70;++a)for(int b=0;b<a;++b)for(int c=0;c<b;++c){
     Mask Z=zero[a]&zero[b]&zero[c];if(size(Z)<want)continue;
     std::vector<int> rows;for(int i=0;i<70;++i)if(size(Z&bit(i)))rows.push_back(i);
     auto rec=[&](auto&& self,int j,Mask H,int k)->bool{
       if(k==want){++families;return possible(H);}
       for(;j+want-k<=int(rows.size());++j)if(self(self,j+1,H|bit(rows[j]),k+1))return true;
       return false;
     };
     if(rec(rec,0,{},0))return true;
   }
   return false;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2; std::ifstream f(argv[1]);std::string s;Checker both[2];int h=std::stoi(argv[2]);if(h<9||h>70)return 2;
 for(int i=0;i<70;++i){if(!(f>>s)||s.size()!=70)return 3;for(int j=0;j<70;++j){
   if(s[j]!='0'&&s[j]!='1')return 4;
   auto& a=s[j]=='1'?both[0].col[j]:both[0].zero[j];a=a|bit(i);
   auto& b=s[j]=='1'?both[1].col[i]:both[1].zero[i];b=b|bit(j);
 }}
 for(auto& q:both){q.want=h;bool v=q.run();std::cout<<"threshold "<<h<<", retained witness "<<v<<", tested slices "<<q.families<<std::endl;}
}
