#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
using namespace std;
int main(){
    const array<int,8> target{3,5,9,18,20,36,72,96};
    uint64_t choices=0,exact=0,full=0;
    for(int code=0;code<823543;code++){
        array<int,7> g{};int v=code;
        for(auto& k:g){k=v%7;v/=7;}
        int image[128]={},inverse[128]={};
        for(int j=0;j<7;j++)inverse[1<<g[j]]|=1<<j;
        for(int t=1;t<128;t++){
            unsigned bit=static_cast<unsigned>(t&-t);
            image[t]=image[t&(t-1)]|(1<<g[countr_zero(bit)]);
            if(t!=(int)bit)inverse[t]=inverse[t^(int)bit]|inverse[bit];
        }
        for(int a=0;a<8;a++)for(int b=0;b<8;b++)if(a!=b){
            choices++;
            array<int,8> output{};int activeColumns=0;bool allRows=true;
            for(int i=0;i<8;i++){
                int fi=(i==a)?b:i;
                int maxSource=target[fi]&inverse[target[i]];
                output[fi]|=maxSource;output[i]|=image[maxSource];
                activeColumns|=maxSource;allRows&=(maxSource!=0);
            }
            if(output==target){exact++;full+=allRows&&activeColumns==127;}
        }
    }
    cout<<"letters "<<choices<<" maximal exact images "<<exact<<" full-support exact images "<<full<<endl;
}
