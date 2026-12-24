/*
 * Independent direct check of the two largest rational-bound cases.
 * Exhaustively append three ordered-by-size residues after a fixed pair.
 * c++ -O3 -std=c++20 rectangles_degrees_alt.cpp -o rectangles_degrees_alt
 * ./rectangles_degrees_alt < rectangles_degrees.txt
 */
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>

namespace {
constexpr int cap=570;
using Counts=std::array<long long,14>;
int letter[5],q,weight,degree;
long long divisors[cap];
bool used[cap];
Counts counts;
void check(bool valid){
    if(!valid){std::cerr<<"Invalid difference counts\n";std::exit(1);}
}
void add(int a){
    int added[4],k=0;
    for(int i=0;i<a;i++){
        int x=(letter[a]+q-letter[i])%q;
        if(!used[x]){
            used[x]=used[q-x]=true;
            added[k++]=x;
        }
    }
    degree+=2*k;
    if(a>=3)counts[(a==3?0:5)+(degree-4)/2]+=weight;
    if(a<4){
        int start=a<2?1:letter[a]+1;
        for(int z=start;z<q;z++)if(z!=letter[1]){
            letter[a+1]=z;
            add(a+1);
        }
    }
    degree-=2*k;
    for(int j=0;j<k;j++)used[added[j]]=used[q-added[j]]=false;
}
void verify(int b,Counts expected){
    q=15*b-1+b%2;
    check(q<cap);
    counts={};
    letter[0]=0;
    for(int j=1;j<q;j++)divisors[j]=0;
    for(int j=1;j<q;j++)divisors[std::gcd(q,j)]++;
    for(int g=1;g<q;g++)if(divisors[g]){
        letter[1]=g;
        weight=static_cast<int>(divisors[g]);
        add(1);
    }
    for(int j=0;j<14;j++){
        // Each unordered a-set has a(a-1) ordered choices of the first pair.
        check(counts[j]*q==(j<5?12:20)*expected[j]);
    }
    std::cout<<"b="<<b<<" direct count passed\n";
}
}
int main(){
    int n=0;
    for(int b=31;b<=64;b++)if((b%2==1&&b<=55)||(b%2==0&&b>=38)){
        int index;
        Counts data;
        check((std::cin>>index)&&index==b);
        for(auto& t:data)check(bool(std::cin>>t));
        if(b==31||b==38){verify(b,data);n++;}
    }
    std::cin>>std::ws;
    check(std::cin.eof()&&n==2);
}
