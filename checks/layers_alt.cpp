/*
 * Independent check. Enumerate all finite first sides of size nine
 * up to the stated normalizations and allow infinity as a column.
 * c++ -O3 -std=c++20 layers_alt.cpp -o layers_alt
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
using U=std::uint64_t;
using Mask=unsigned __int128;
using Set=std::uint32_t;
constexpr Mask bit(int i){return Mask(1)<<i;}
int first(Mask x){return U(x)?std::countr_zero(U(x)):64+std::countr_zero(U(x>>64));}
int size(Mask x){return std::popcount(U(x))+std::popcount(U(x>>64));}
void check(bool ok,const char* why){
    if(!ok){std::cerr<<"Failure in "<<why<<'\n';std::exit(1);}
}
int plus(int x,int y){
    int z=0;
    for(int w=1;w<=9;w*=3)z+=w*((x/w+y/w)%3);
    return z;
}
int neg(int x){return plus(x,x);}
int times(int x,int y){
    int poly[5]{};
    for(int i=0,u=1;i<3;i++,u*=3)for(int j=0,v=1;j<3;j++,v*=3)
        poly[i+j]+=(x/u%3)*(y/v%3);
    for(int i=4;i>=3;i--){
        poly[i-3]+=poly[i];
        poly[i-2]+=poly[i];
    }
    return poly[0]%3+3*(poly[1]%3)+9*(poly[2]%3);
}
bool square[27];
int colour[82][82],row[9];
void build(int offset){
    int local[27][27]{};
    for(int c=0;c<27;c++){
        local[c][c]=c;
        for(int z=1;z<27;z++)if(square[z]){
            int x=plus(c,times(offset,z));
            int y=plus(x,z);
            local[x][y]=local[y][x]=c;
        }
    }
    for(int x=0;x<=81;x++)for(int y=0;y<=81;y++){
        if(x==81||y==81)colour[x][y]=std::min(x,y);
        else if(x/27==y/27)colour[x][y]=local[x%27][y%27]+27*(x/27);
        else colour[x][y]=neg(plus(x%27,y%27))+27*(3-x/27-y/27);
    }
    for(int x=0;x<=81;x++){
        Mask seen=0;
        for(int y=0;y<=81;y++)if(x!=y){
            check(colour[x][y]==colour[y][x],"symmetry");
            seen|=bit(colour[x][y]);
        }
        check(seen==bit(81)-1&&colour[x][x]==x,"Latin square");
    }
}
Mask adjacent[82],incident[81],labels[82];
template<int k> bool clique(Mask m){
    if constexpr(k==1)return bool(m);
    else{
        while(size(m)>=k){
            int x=first(m);
            m&=m-1;
            if(clique<k-1>(m&adjacent[x]))return true;
        }
        return false;
    }
}

template<int k>bool witness(){
    constexpr int q=9*k;
    Mask allowed=bit(q)-1;
    if(k==3&&row[2]==81)allowed^=bit(row[0])|bit(row[1]);
    else allowed|=bit(81);
    std::fill_n(incident,q,0);
    for(Mask a=allowed;a;a&=a-1){
        int y=first(a);
        Mask L=0;
        for(int i=0;i<k;i++){
            int c=colour[row[i]][y];
            L|=bit(c);
            incident[c]|=bit(y);
        }
        check(size(L)==k,"column size");
        labels[y]=L;
    }
    for(Mask a=allowed;a;a&=a-1){
        int y=first(a);
        Mask hit=0;
        for(int i=0;i<k;i++)hit|=incident[colour[row[i]][y]];
        adjacent[y]=allowed&~hit;
    }
    for(Mask a=incident[0];a;a&=a-1){
        int x=first(a);
        int next=first((bit(q)-1)^labels[x]);
        for(Mask b=incident[next]&adjacent[x];b;b&=b-1){
            if(clique<7>(adjacent[x]&adjacent[first(b)]))return true;
        }
    }
    return false;
}

std::vector<Set> layers[10],affine[10],translations[10];
using Action=std::array<Set,27>;
std::vector<Action> maps,shifts;

bool maximal(Set m,const std::vector<Action>& actions){
    for(const auto& g:actions){
        Set y=0;
        for(Set v=m;v;v&=v-1)y|=g[std::countr_zero(v)];
        if(y>m)return false;
    }
    return true;
}
void subsets(int n,int k,int start,Set m){
    if(k==0){
        if(n<=3)layers[n].push_back(m);
        if(n<=4&&maximal(m,shifts))translations[n].push_back(m);
        if(n>=3&&maximal(m,maps))affine[n].push_back(m);
        return;
    }
    for(int x=start;x<=27-k;x++)subsets(n,k-1,x+1,m|(1U<<x));
}
int append(int j,int layer,Set m){
    for(;m;m&=m-1)row[j++]=27*layer+std::countr_zero(m);
    return j;
}
void solve(){
    int small=0;
    // The affine group is transitive on unordered finite pairs.
    // Normalize two finite members of the triple to zero and one.
    row[0]=0;row[1]=1;
    for(int i=2;i<=27;i++){
        row[2]=i==27?81:i;
        check(!witness<3>(),"K3,9");
        small++;
    }
    check(small==26,"small tests");
    for(int t=0;t<27;t++)for(int z=1;z<27;z++)if(square[z]){
        Action g{};
        for(int a=0;a<27;a++)g[a]=1U<<plus(times(z,a),t);
        maps.push_back(g);
        if(z==1)shifts.push_back(g);
    }
    for(int i=0;i<=9;i++)subsets(i,i,0,0);
    long long total=0;
    for(int i=3;i<=9;i++)for(int j=0;j<=4;j++){
        int k=9-i-j;
        if(k<0||j>i||k>j)continue;
        for(Set x:affine[i]){
            append(0,0,x);
            for(Set y:translations[j]){
                append(i,1,y);
                for(Set z:layers[k]){
                    append(i+j,2,z);
                    check(!witness<9>(),"K9,9");
                    total++;
                }
            }
        }
        std::cout<<"Profile "<<i<<' '<<j<<' '<<k<<", cumulative "<<total<<std::endl;
    }
    check(total==8453247,"all finite first sides");
    std::cout<<"Passed 26 normalized triples and 8453247 lists\n";
}
}
int main(){
    for(int x=1;x<27;x++)square[times(x,x)]=true;
    build(1);
    for(int i=0;i<9;i++)row[i]=i;
    check(witness<3>()&&witness<9>(),"midpoint controls");
    build(9);
    solve();
}
