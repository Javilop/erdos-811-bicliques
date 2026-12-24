/*
 * Independent checker for rectangles_starters.txt.
 * c++ -O3 -std=c++20 rectangles_alt.cpp -o rectangles_alt
 * ./rectangles_alt < rectangles_starters.txt
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
constexpr int cap=240;
using U=std::uint64_t;
using Side=std::array<int,5>;
void check(bool ok,const char* why){
    if(!ok){std::cerr<<"Failure in "<<why<<'\n';std::exit(1);}
}
int b,q;
int value[cap][cap],mul[cap][cap],delta[cap][cap];
int smallest[cap],distance_class[cap][cap];
std::vector<int> units,attain[cap];
Side a;

void setup(int width,int u,const std::vector<int>& offset){
    b=width;q=5*b-(b%2==0);
    check(q>1&&q<cap&&0<u&&u<q&&std::gcd(u,q)==1,"field of letters");
    for(int x=0;x<q;x++)for(int y=0;y<q;y++)delta[x][y]=(y-x+q)%q;
    // Invert the orientation of a finite edge to recover its label.
    for(int x=0;x<=q;x++){
        bool used[cap]{};
        for(int y=0;y<=q;y++){
            int t;
            if(x==y)t=q;
            else if(x==q||y==q)t=std::min(x,y);
            else{
                int d=delta[x][y];
                t=d<=q/2?(q+x-offset[d])%q:(q+y-offset[q-d])%q;
            }
            check(!used[t],"matching");
            used[t]=true;
            value[x][y]=t;
        }
    }
    units.clear();
    int r=1;
    do{
        units.push_back(r);
        for(int x=0;x<q;x++)mul[r][x]=(r*x)%q;
        mul[r][q]=q;
        r=r*u%q;
    }while(r!=1);
    for(int x=0;x<=q;x++)for(int y=0;y<=q;y++)
        check(value[mul[u][x]][mul[u][y]]==mul[u][value[x][y]],"action");
    for(int d=1;d<q;d++){
        smallest[d]=q;
        for(int t:units)smallest[d]=std::min(smallest[d],mul[t][d]);
        attain[d].clear();
        for(int t:units)if(mul[t][d]==smallest[d])attain[d].push_back(t);
    }
    for(int x=0;x<q;x++)for(int y=0;y<q;y++)if(x!=y)
        distance_class[x][y]=std::min(smallest[delta[x][y]],smallest[delta[y][x]]);
}

// Number of orbits of k-subsets of finite letters by fixed-point counting.
long long expected(int k){
    long long total=0;
    for(int t:units)for(int j=0;j<q;j++){
        bool used[cap]{};
        long long poly[6]={1};
        for(int x=0;x<q;x++)if(!used[x]){
            int y=x,l=0;
            do{
                used[y]=true;
                y=(mul[t][y]+j)%q;
                l++;
            }while(y!=x);
            for(int i=k;i>=l;i--)poly[i]+=poly[i-l];
        }
        total+=poly[k];
    }
    long long den=q*static_cast<long long>(units.size());
    check(total%den==0,"orbit division");
    return total/den;
}

template<int W> struct Vec{
    U w[W];
    void toggle(int i){w[i/64]^=U(1)<<(i%64);}
    bool at(int i)const{return w[i/64]&(U(1)<<(i%64));}
    void add(const Vec& x){for(int i=0;i<W;i++)w[i]^=x.w[i];}
    int weight()const{int s=0;for(U y:w)s+=std::popcount(y);return s;}
    bool dot(const Vec& x)const{
        U v=0;
        for(int i=0;i<W;i++)v^=w[i]&x.w[i];
        return std::popcount(v)%2;
    }
};

// One equation per colour, using the largest column index as pivot.
// Right sides are processed simultaneously. Index zero requests all
// ones, other indices toggle a possible deleted colour.
template<int W,int R> struct Equations{
    struct Eq {Vec<W> v;Vec<R> rhs;};
    Eq basis[cap],eq[cap];
    bool occupied[cap];
    Vec<W> avoid;
    Vec<W> homogeneous[32];
    int free_count;
    Vec<R> valid;

    void insert(Eq line){
        for(int j=W-1;j>=0;j--)while(line.v.w[j]){
            int y=64*j+63-std::countl_zero(line.v.w[j]);
            if(!occupied[y]){
                occupied[y]=true;
                basis[y]=line;
                return;
            }
            line.v.add(basis[y].v);
            line.rhs.add(basis[y].rhs);
        }
        for(int j=0;j<R;j++)valid.w[j]&=~line.rhs.w[j];
    }
    Vec<W> solution(int rhs,int free)const{
        Vec<W> z{};
        if(free>=0)z.toggle(free);
        for(int y=0;y<=q;y++)if(occupied[y]){
            const Eq& line=basis[y];
            if(line.v.dot(z)!=(rhs>=0&&line.rhs.at(rhs)))z.toggle(y);
        }
        return z;
    }
    bool search(Vec<W> z,int j,int c,bool inf)const{
        if(j>0){
            if(search(z,j-1,c,inf))return true;
            z.add(homogeneous[j-1]);
            return search(z,j-1,c,inf);
        }
        if(z.weight()!=b)return false;
        int common=0;
        for(int x:a)common+=z.at(x);
        if(c>=0){
            if(common||!z.at(inf?c:q))return false;
        }else if(b%2==0&&common!=1)return false;
        bool used[cap]{};
        for(int y=0;y<=q;y++)if(z.at(y))for(int x:a){
            if(x==y&&b%2==0)continue;
            if(c>=0&&std::max(x,y)==q&&std::min(x,y)==c)continue;
            int label=x==y?x:value[x][y];
            check(label<q&&!used[label],"witness decoding");
            used[label]=true;
        }
        return true;
    }
    bool witness(){
        bool inf=a.back()==q;
        avoid={};
        for(int x:a)avoid.toggle(x);
        int target[cap],number=1;
        target[0]=-1;
        if(b%2==0){
            for(int c=0;c<q;c++)if(avoid.at(c)!=inf)target[number++]=c;
        }
        check(number<=R*64,"right sides");
        valid={};
        for(int i=0;i<number;i++)valid.toggle(i);
        for(int c=0;c<q;c++)eq[c]={{},valid};
        for(int i=1;i<number;i++)eq[target[i]].rhs.toggle(i);
        std::fill_n(occupied,q+1,false);
        for(int y=0;y<=q;y++){
            if(b%2&&inf&&avoid.at(y)){
                Eq line{};
                line.v.toggle(y);
                insert(line);
                continue;
            }
            for(int x:a){
                if(x!=y)eq[value[x][y]].v.toggle(y);
                else if(b%2)eq[y].v.toggle(y);
            }
        }
        for(int c=q-1;c>=0;c--)insert(eq[c]);
        free_count=0;
        for(int y=0;y<=q;y++)if(!occupied[y]){
            check(free_count<32,"free variables");
            homogeneous[free_count++]=solution(-1,y);
        }
        for(int i=0;i<number;i++)if(valid.at(i)&&search(solution(i,-1),free_count,target[i],inf))return true;
        return false;
    }
};

// Lexicographically smallest sorted affine image. Its first two entries
// must be zero and the least positive transformed directed difference.
template<int K> bool canonical(){
    for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j){
        int d=delta[a[i]][a[j]];
        if(smallest[d]!=a[1])continue;
        for(int u:attain[d]){
            int other[3],pos=0;
            for(int h=0;h<K;h++)if(h!=i&&h!=j)other[pos++]=mul[u][delta[a[i]][a[h]]];
            std::sort(other,other+K-2);
            if(std::lexicographical_compare(other,other+K-2,a.begin()+2,a.begin()+K))return false;
        }
    }
    return true;
}
template<int K,int W,int R> long long enumerate(Equations<W,R>& system,int i){
    if(i==K){
        if(!canonical<K>())return 0;
        if constexpr(K==4)a[4]=q;
        check(!system.witness(),"unexpected projection");
        return 1;
    }
    long long count=0;
    for(int x=a[i-1]+1;x<=q-(K-i);x++){
        if(i==1&&distance_class[0][x]!=x)continue;
        bool accept=true;
        for(int j=0;j<i&&i!=1;j++)if(distance_class[a[j]][x]<a[1]){
            accept=false;
            break;
        }
        if(accept){
            a[i]=x;
            count+=enumerate<K>(system,i+1);
        }
    }
    return count;
}

template<int W> long long verify(){
    a[0]=0;
    Equations<W,1> finite;
    Equations<W,W> extra;
    long long x=enumerate<5>(finite,1),y=enumerate<4>(extra,1);
    check(x==expected(5)&&y==expected(4),"Burnside count");
    std::cout<<"b="<<b<<" finite orbits="<<x<<" infinity orbits="<<y<<std::endl;
    return x+y;
}
void controls(){
    Equations<1,1> test;
    for(int k:{5,6}){
        int r=5*k-(k%2==0);
        std::vector<int> s(1);
        for(int j=1;j<=r/2;j++)s.push_back((r-j)*(r+1)/2%r);
        setup(k,1,s);
        a={0,1,2,3,4};
        check(test.witness(),"midpoint control");
    }
    setup(6,1,{0,6,14,8,24,20,26,12,9,18,23,2,10,21,1});
    a={0,7,9,10,29};
    check(test.witness(),"deleted column control");
    setup(5,1,{0,3,13,2,12,14,20,11,23,24,7,10,22});
    a={0,3,9,10,25};
    check(!test.witness(),"no projection control");
}
}
int main(){
    controls();
    long long total=0;
    for(int width=5;width<=45;width++){
        if(width%2==0&&width>36)continue;
        int index,u;
        check((std::cin>>index>>u)&&index==width,"file order");
        int r=5*width-(width%2==0);
        std::vector<int> s(1);
        for(int j=1;j<=r/2;j++){
            int x;
            check((std::cin>>x)&&x>=1&&x<r,"starter data");
            s.push_back(x);
        }
        setup(width,u,s);
        total+=q<64?verify<1>():q<128?verify<2>():q<192?verify<3>():verify<4>();
    }
    std::cin>>std::ws;
    check(std::cin.eof(),"unexpected data");
    std::cout<<"Passed all 37 cases, "<<total<<" affine orbits\n";
}
