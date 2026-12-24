/*
 * Exclusion of projected K_{5,b} copies in the indicated cyclic starters.
 * Compile with c++ -O3 -std=c++20 rectangles_check.cpp -o rectangles.
 * Run ./rectangles < rectangles_starters.txt for all 37 instances.
 * The --quick option checks incidence, symmetry, controls and file structure.
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>

namespace {
constexpr int N=280;
using U=std::uint64_t;
using Side=std::array<int,5>;

void require(bool ok,const char* why){
    if(!ok){
        std::fprintf(stderr,"Check failed for %s\n",why);
        std::exit(EXIT_FAILURE);
    }
}

// Finite letters and labels are 0,...,q-1. Letter q is infinity.
int b,q,n,order;
int label[N][N],action[N][N];
long long visited,solutions;
int largest_kernel;

void build(int width,int multiplier,const int *s){
    b=width;
    q=5*b-1+b%2;
    n=q+1;
    require(n<=N&&b>=5,"size");
    require(1<=multiplier&&multiplier<q&&std::gcd(multiplier,q)==1,"unit");
    for(int i=1;i<=q/2;i++)require(0<s[i]&&s[i]<q,"offset range");
    for(int i=0;i<n;i++)std::fill_n(label[i],n,q);
    auto paint=[](int x,int y,int c){
        require(x!=y&&label[x][y]==q,"edge partition");
        label[x][y]=label[y][x]=c;
    };
    for(int c=0;c<q;c++){
        paint(c,q,c);
        for(int i=1;i<=q/2;i++){
            int x=(s[i]+c)%q;
            paint(x,(x+i)%q,c);
        }
    }
    auto shift=[](int x){return x==q?q:(x+1)%q;};
    auto times=[multiplier](int x){return x==q?q:x*multiplier%q;};
    for(int x=0;x<n;x++){
        bool seen[N]{};
        for(int y=0;y<n;y++)if(x!=y){
            int c=label[x][y];
            require(c<q&&!seen[c],"one-factorization");
            seen[c]=true;
            require(label[shift(x)][shift(y)]==shift(c),"translation");
            require(label[times(x)][times(y)]==times(c),"multiplier");
        }
    }
    order=1;
    for(int t=multiplier;t!=1;t=times(t)){
        require(order<q,"multiplier order");
        for(int x=0;x<q;x++)action[order][x]=t*x%q;
        order++;
    }
}

template<int W> struct Bits{
    U word[W];
    void add(int i){word[i/64]|=U(1)<<(i%64);}
    void remove(int i){word[i/64]&=~(U(1)<<(i%64));}
    bool test(int i)const{return (word[i/64]>>(i%64))&1;}
    int size()const{
        int z=0;
        for(U x:word)z+=std::popcount(x);
        return z;
    }
    void operator^=(const Bits& m){
        for(int j=0;j<W;j++)word[j]^=m.word[j];
    }
};

template<int W> struct Check{
    using M=Bits<W>;
    Side row{};
    M all{},inside{},basis[N],combination[N],kernel[20];
    bool pivot[N];
    int dim;

    Check(){
        require(n<=64*W,"mask size");
        for(int c=0;c<q;c++)all.add(c);
    }

    // c=-1 denotes the all-ones target. Otherwise omit the edge
    // of colour c incident to infinity and enforce both its endpoints.
    bool candidate(const M& side,int c,bool inf)const{
        if(side.size()!=b)return false;
        int common=0;
        for(int x:row)common+=side.test(x);
        if(b%2){
            if(inf&&common)return false;
        }else if(c<0){
            if(common!=1)return false;
        }else if(common||!side.test(inf?c:q))return false;

        // Independently check every surviving assignment directly.
        M used{};
        for(int y=0;y<n;y++)if(side.test(y)){
            for(int x:row){
                if(x==y&&!(b%2))continue;
                if(c>=0&&((x==q&&y==c)||(x==c&&y==q)))continue;
                int t=x==y?x:label[x][y];
                require(t<q&&!used.test(t),"decoding a solution");
                used.add(t);
            }
        }
        require(used.size()==q,"full coverage");
        return true;
    }

    // Reduce a target or column by the lowest occupied pivot.
    // The returned integer is q if the reduction is zero.
    int reduce(M& mask,M& z)const{
        for(int j=0;j<W;j++)while(mask.word[j]){
            int c=j*64+std::countr_zero(mask.word[j]);
            if(!pivot[c])return c;
            mask^=basis[c];
            z^=combination[c];
        }
        return q;
    }

    bool solve(int c,bool inf)const{
        M target=all,z{};
        if(c>=0)target.remove(c);
        if(reduce(target,z)!=q)return false;
        // Reflected Gray order enumerates all affine solutions.
        for(unsigned i=0;;i++){
            solutions++;
            if(candidate(z,c,inf))return true;
            if(i+1==(1U<<dim))return false;
            z^=kernel[std::countr_zero(i+1)];
        }
    }

    bool projection(){
        visited++;
        bool inf=row[4]==q;
        inside=M{};
        for(int x:row)inside.add(x);
        std::fill_n(pivot,n,false);
        dim=0;
        for(int y=0;y<n;y++){
            if((b%2)&&inf&&inside.test(y))continue;
            M mask{},z{};
            for(int x:row){
                if(x!=y)mask.add(label[x][y]);
                else if(b%2)mask.add(x);
            }
            z.add(y);
            int c=reduce(mask,z);
            if(c==q){
                require(dim<20,"kernel bound");
                kernel[dim++]=z;
            }else{
                pivot[c]=true;
                basis[c]=mask;
                combination[c]=z;
            }
        }
        largest_kernel=std::max(largest_kernel,dim);
        if(solve(-1,inf))return true;
        if(b%2)return false;
        if(inf){
            for(int c=0;c<q;c++)if(!inside.test(c)&&solve(c,true))return true;
        }else{
            for(int c:row)if(solve(c,false))return true;
        }
        return false;
    }

    // Require that the closing cyclic gap is largest among the
    // gaps of every multiplicative image. Ties are retained.
    template<int K> bool normalized()const{
        int gap=q-row[K-1];
        for(int i=1;i<order;i++){
            int x=action[i][row[1]],y=action[i][row[2]],z=action[i][row[3]];
            auto pair=[](int& a,int& d){
                int small=std::min(a,d);
                d=std::max(a,d);
                a=small;
            };
            pair(x,y);
            if constexpr(K==5){
                int w=action[i][row[4]];
                pair(z,w);
                pair(x,z);
                pair(y,w);
                pair(y,z);
                if(w-z>gap||q-w>gap)return false;
            }else{
                pair(y,z);
                pair(x,y);
                if(q-z>gap)return false;
            }
            if(x>gap||y-x>gap||z-y>gap)return false;
        }
        return true;
    }

    template<int K> void rows(int j,int largest){
        if(j==K){
            if(!normalized<K>())return;
            if constexpr(K==4)row[4]=q;
            require(!projection(),"rainbow projection");
            return;
        }
        for(int x=row[j-1]+1;x<=q-(K-j);x++){
            int gap=std::max(largest,x-row[j-1]);
            if(x+gap>q)break;
            row[j]=x;
            rows<K>(j+1,gap);
        }
    }

    void run(){
        row[0]=0;
        rows<5>(1,0);
        auto finite=visited;
        rows<4>(1,0);
        require(visited>finite&&finite>0,"nonempty families");
        std::printf("b=%d q=%d order=%d finite=%lld infinity=%lld nullity=%d solutions=%lld\n",
                    b,q,order,finite,visited-finite,largest_kernel,solutions);
        std::fflush(stdout);
    }
};

void controls(){
    int s[N]{};
    for(int width:{5,6}){
        int r=5*width-1+width%2;
        for(int i=1;i<=r/2;i++)s[i]=(-i*(r+1)/2%r+r)%r;
        build(width,1,s);
        Check<1> trial;
        trial.row={0,1,2,3,4};
        require(trial.projection(),"midpoint control");
        require(trial.solve(-1,false),"common letter control");
    }
    int first[]={0,16,23,18,3,5,20,8,4,19,1,24,2,9,13};
    build(6,1,first);
    Check<1> outside;
    outside.row={0,4,11,12,20};
    require(outside.projection()&&outside.solve(11,false),"deletion in second part");
    int second[]={0,6,14,8,24,20,26,12,9,18,23,2,10,21,1};
    build(6,1,second);
    Check<1> inside;
    inside.row={0,7,9,10,29};
    require(inside.projection()&&inside.solve(5,true),"deletion in first part");
    int no[]={0,3,13,2,12,14,20,11,23,24,7,10,22};
    build(5,1,no);
    Check<1> negative;
    negative.row={0,1,2,3,4};
    require(!negative.projection(),"negative control");
}
}

int main(int argc,char **argv){
    bool quick=argc==2&&std::strcmp(argv[1],"--quick")==0;
    require(argc==1||quick,"command line");
    controls();
    int cases=0;
    long long total=0;
    for(int width=5;width<=45;width++){
        if(width%2==0&&width>36)continue;
        int r=5*width-1+width%2;
        int index,t,s[N]{};
        require(std::scanf("%d%d",&index,&t)==2&&index==width,"ordered instance");
        for(int i=1;i<=r/2;i++)require(std::scanf("%d",s+i)==1,"offset");
        build(width,t,s);
        cases++;
        if(quick)continue;
        visited=solutions=largest_kernel=0;
        if(n<=64)Check<1>{}.run();
        else if(n<=128)Check<2>{}.run();
        else if(n<=192)Check<3>{}.run();
        else if(n<=256)Check<4>{}.run();
        else Check<5>{}.run();
        total+=visited;
    }
    char extra;
    require(cases==37&&std::scanf(" %c",&extra)==EOF,"all data read");
    if(quick)std::puts("Passed controls and 37 starter checks. No full enumeration requested.");
    else std::printf("Passed controls and 37 exclusions, total %lld lists\n",total);
}
