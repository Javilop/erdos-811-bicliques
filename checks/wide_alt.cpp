/*
 * Independent checker for wide_starters.txt.
 * c++ -O3 -std=c++20 wide_alt.cpp -o wide_alt
 * ./wide_alt < wide_starters.txt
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
constexpr int cap=128;
int rows;
using U=std::uint64_t;
using Side=std::vector<int>;
void check(bool ok,const char* why){
    if(!ok){std::cerr<<"Failure in "<<why<<'\n';std::exit(1);}
}
int b,q;
int value[cap][cap],mul[cap][cap],delta[cap][cap];
int smallest[cap],distance_class[cap][cap];
std::vector<int> units,attain[cap];
Side a;

void setup(int width,int u,const std::vector<int>& offset){
    b=width;q=rows*b-((rows*b)%2==0);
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
        long long poly[10]={1};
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
            if(j>10){
                int fixed=0;
                for(int l=0;l<=q;l++)if(z.at(l)){
                    bool variable=false;
                    for(int i=0;i<j;i++)if(homogeneous[i].at(l)){variable=true;break;}
                    if(!variable&&++fixed>b)return false;
                }
            }
            if(search(z,j-1,c,inf))return true;
            z.add(homogeneous[j-1]);
            return search(z,j-1,c,inf);
        }
        if(z.weight()!=b)return false;
        int common=0;
        for(int x:a)common+=z.at(x);
        if(c>=0){
            if(common||!z.at(inf?c:q))return false;
        }else if((rows*b)%2==0&&common!=1)return false;
        bool used[cap]{};
        for(int y=0;y<=q;y++)if(z.at(y))for(int x:a){
            if(x==y&&(rows*b)%2==0)continue;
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
        if((rows*b)%2==0){
            for(int c=0;c<q;c++)if(avoid.at(c)!=inf)target[number++]=c;
        }
        check(number<=R*64,"right sides");
        valid={};
        for(int i=0;i<number;i++)valid.toggle(i);
        for(int c=0;c<q;c++)eq[c]={{},valid};
        for(int i=1;i<number;i++)eq[target[i]].rhs.toggle(i);
        std::fill_n(occupied,q+1,false);
        for(int y=0;y<=q;y++){
            if((rows*b)%2&&inf&&avoid.at(y)){
                Eq line{};
                line.v.toggle(y);
                insert(line);
                continue;
            }
            for(int x:a){
                if(x!=y)eq[value[x][y]].v.toggle(y);
                else if((rows*b)%2)eq[y].v.toggle(y);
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
            int other[K-2],pos=0;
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
        if(K<rows)a[rows-1]=q;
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

template<int A> long long verify(){
    a.assign(A,0);
    Equations<2,1> finite;
    Equations<2,2> extra;
    long long x=enumerate<A>(finite,1),y=enumerate<A-1>(extra,1);
    check(x==expected(A)&&y==expected(A-1),"Burnside count");
    std::cout<<"a="<<A<<" b="<<b<<" finite orbits="<<x<<" infinity orbits="<<y<<std::endl;
    return x+y;
}
void controls(){
    Equations<2,2> test;
    for(rows=6;rows<=9;rows++){
        int k=rows+1;
        int r=rows*k-1;
        std::vector<int> s(1);
        for(int j=1;j<=r/2;j++)s.push_back((r-j)*(r+1)/2%r);
        setup(k,1,s);
        a.resize(rows);
        std::iota(a.begin(),a.end(),0);
        check(test.witness(),"midpoint control");
    }
}
}
int main(int argc,char **argv){
    controls();
    int pick=argc>1?std::atoi(argv[1]):0;
    int tail=argc>2?std::atoi(argv[2]):0;
    long long total=0;
    int done=0;
    for(int A=6;A<=9;A++){
        int limit=A==6?20:A==7?14:A==8?12:10;
        for(int width=A+1;width<=limit;width++){
            int index,u;
            check((std::cin>>rows>>index>>u)&&rows==A&&index==width,"file order");
            int r=A*width-((A*width)%2==0);
            std::vector<int> s(1);
            for(int j=1;j<=r/2;j++){
                int x;
                check((std::cin>>x)&&x>=1&&x<r,"starter data");
                s.push_back(x);
            }
            setup(width,u,s);
            if((pick&&A!=pick)||(tail&&width!=tail))continue;
            if(A==6)total+=verify<6>();
            if(A==7)total+=verify<7>();
            if(A==8)total+=verify<8>();
            if(A==9)total+=verify<9>();
            done++;
        }
    }
    std::cin>>std::ws;
    check(done>0&&std::cin.eof(),"unexpected data or empty selection");
    std::cout<<"Passed "<<done<<" cases, "<<total<<" affine orbits\n";
}
