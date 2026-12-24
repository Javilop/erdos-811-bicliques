/*
 * Count finite sets of four and five residues by number of nonzero
 * differences, for the intermediate cases in rectangles.tex.
 * c++ -O3 -std=c++20 rectangles_degrees.cpp -o rectangles_degrees
 * ./rectangles_degrees > rectangles_degrees.txt
 */
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <numeric>

namespace {
constexpr int N=960;
using Count=long long;
using Table=std::array<std::array<Count,21>,6>;
int dist[N][N];
bool used[N],seen[N];

void require(bool ok,const char* why){
    if(!ok){
        std::fprintf(stderr,"Check failed for %s\n",why);
        std::exit(EXIT_FAILURE);
    }
}
Count binomial(int n,int k){
    Count v=1;
    for(int i=1;i<=k;i++)v=v*(n-i+1)/i;
    return v;
}

Table count(int q){
    require(q>=7&&q<N&&q%2==1,"odd order");
    for(int x=0;x<q;x++)for(int y=0;y<q;y++)
        dist[x][y]=std::min((x-y+q)%q,(y-x+q)%q);
    Table h{};
    // Translate the first entry to zero. Replace the second entry
    // by its gcd with q, and count the third and fourth in sorted order.
    for(int g=1;g<q;g++)if(q%g==0){
        int multiplicity=0;
        for(int t=1;t<q;t++)multiplicity+=std::gcd(t,q)==g;
        for(int x=1;x<q;x++)if(x!=g)
        for(int y=x+1;y<q;y++)if(y!=g){
            int a[]={0,g,x,y};
            int old[6],l=0;
            for(int i=0;i<4;i++)for(int j=0;j<i;j++){
                int d=dist[a[i]][a[j]];
                if(!used[d]){
                    old[l++]=d;
                    used[d]=true;
                }
            }
            h[4][2*l]+=multiplicity;

            // A fifth point adds four new distances except at these
            // midpoints and sums minus one element. Remove duplicates.
            int exceptional[30],r=0;
            for(int z:a)seen[z]=true;
            auto add=[&](int z){
                if(z<0)z+=q;
                if(z>=q)z-=q;
                if(!seen[z]){
                    require(r<30,"exceptional set size");
                    exceptional[r++]=z;
                    seen[z]=true;
                }
            };
            for(int i=0;i<4;i++)for(int j=0;j<=i;j++){
                int sum=a[i]+a[j];
                if(i!=j)add((sum+q*(sum%2))/2);
                for(int k=0;k<4;k++)if(k!=i&&k!=j)add(sum-a[k]);
            }
            h[5][2*l+8]+=Count(multiplicity)*(q-4-r);
            for(int j=0;j<r;j++){
                int z=exceptional[j];
                int r0=dist[z][0],r1=dist[z][g],r2=dist[z][x],r3=dist[z][y];
                int k=l+(!used[r0])+(!used[r1]&&r1!=r0)
                       +(!used[r2]&&r2!=r1&&r2!=r0)
                       +(!used[r3]&&r3!=r2&&r3!=r1&&r3!=r0);
                h[5][2*k]+=multiplicity;
                seen[z]=false;
            }
            for(int z:a)seen[z]=false;
            for(int j=0;j<l;j++)used[old[j]]=false;
        }
    }
    for(int a:{4,5}){
        Count total=0;
        int divisor=(a==4?12:60);
        for(Count& t:h[a]){
            require(t*q%divisor==0,"unordered count");
            t=t*q/divisor;
            total+=t;
        }
        require(total==binomial(q,a)&&h[a][0]==0&&h[a][2]==0,"number of subsets");
    }
    return h;
}

void controls(){
    // Small odd composite orders include 3-, 5- and 7-torsion.
    for(int q:{7,9,15,21,25,27}){
        Table direct{};
        int a[5];
        auto extend=[&](auto&& rec,int k,int start)->void{
            if(k>=4){
                bool present[28]{};
                int degree=0;
                for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j){
                    int d=(a[i]+q-a[j])%q;
                    degree+=!present[d];
                    present[d]=true;
                }
                direct[k][degree]++;
            }
            if(k==5)return;
            for(int x=start;x<q;x++){
                a[k]=x;
                rec(rec,k+1,x+1);
            }
        };
        extend(extend,0,0);
        require(count(q)==direct,"direct count");
    }
}
}
int main(){
    controls();
    for(int b=31;b<=64;b++){
        if((b%2==0&&b<38)||(b%2==1&&b>55))continue;
        int q=15*b-1+b%2;
        Table h=count(q);
        std::printf("%d",b);
        for(int a:{4,5})for(int d=4;d<=a*(a-1);d+=2)std::printf(" %lld",h[a][d]);
        std::puts("");
        std::fflush(stdout);
    }
}
