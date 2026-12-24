/*
 * Check all unequal remaining pairs with smaller side 6 to 9.
 * See the article and README for the coverage and the --quick option.
 * With two integers, only process lists whose third finite entry
 * has the given zero-based residue modulo the second argument.
 */
#include <type_traits>
#include <algorithm>
#include <array>
#include <random>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>

namespace {
constexpr int N=128;
int a, residue=0, modulus=1;
long long slow_calls, screened;
using U=std::uint64_t;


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
    q=a*b-1+a*b%2;
    n=q+1;
    require(n<=N&&a>=6&&a<=9&&b>=a,"size");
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


using Word=__uint128_t;
inline Word bit(int i){return Word(1)<<i;}
struct Pair{Word u,w;};
Word edge[90][89];
void init9(){
 for(int x=0;x<90;x++)for(int y=0;y<90;y++)if(x!=y)edge[x][label[x][y]]=bit(y);
}
template<int A> struct Check{
    using Side=std::array<int,A>;
    static constexpr int W=2;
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
        if(a*b%2){
            if(inf&&common)return false;
        }else if(c<0){
            if(common!=1)return false;
        }else if(common||!side.test(inf?c:q))return false;

        // Independently check every surviving assignment directly.
        M used{};
        for(int y=0;y<n;y++)if(side.test(y)){
            for(int x:row){
                if(x==y&&!(a*b%2))continue;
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

// For a large binary nullity, fall back on an exact cover of
    // colours by columns. We need one short column in the even case.
    using Wd=__uint128_t;
    static Wd bit(int i){return Wd(1)<<i;}
    static int low(Wd x){return U(x)?std::countr_zero(U(x)):64+std::countr_zero(U(x>>64));}
    static int card(Wd x){return std::popcount(U(x))+std::popcount(U(x>>64));}
    Wd col[N], support[N], conflicts[N];
    bool exact(Wd left,Wd avail,int needed)const{
        if(!needed)return left==0;
        if(!left||card(avail)<needed)return false;
        int least=n+1;
        Wd test=0;
        for(Wd x=left;x;x&=x-1){
            Wd can=avail&support[low(x)];
            int count=card(can);
            if(!count)return false;
            if(count<least){
                least=count;
                test=can;
                if(count==1)break;
            }
        }
        for(Wd x=test;x;x&=x-1){
            int y=low(x);
            if(exact(left^col[y],avail&~conflicts[y],needed-1))return true;
        }
        return false;
    }
    bool slow(){
        slow_calls++;
        Wd labels=bit(q)-1, avail=bit(n)-1;
        bool odd=(a*b)%2, inf=row.back()==q;
        if(!odd||inf)for(int x:row)avail^=bit(x);
        std::fill_n(support,q,0);
        std::fill_n(col,n,0);
        for(int x:row)for(int y=0;y<n;y++){
            if(x==y&&(!odd||x==q))continue;
            int c=x==y?x:label[x][y];
            support[c]|=bit(y);
            col[y]|=bit(c);
        }
        for(int y=0;y<n;y++){
            Wd hit=0;
            for(Wd x=col[y];x;x&=x-1)hit|=support[low(x)];
            conflicts[y]=hit;
        }
        if(odd)return exact(labels,avail,b);
        for(int y:row)if(exact(labels^col[y],avail&~conflicts[y],b-1))return true;
        for(int c=0;c<q;c++){
            int y=inf?c:q;
            if(!(avail&bit(y))||!(col[y]&bit(c)))continue;
            Wd fixed=col[y]^bit(c), rest=avail^bit(y);
            for(Wd x=fixed;x;x&=x-1)rest&=~support[low(x)];
            if(exact(labels^fixed,rest,b-1))return true;
        }
        return false;
    }

    bool projection(){
        visited++;
        bool inf=row[A-1]==q;
        inside=M{};
        for(int x:row)inside.add(x);
        std::fill_n(pivot,n,false);
        dim=0;
        for(int y=0;y<n;y++){
            if((a*b%2)&&inf&&inside.test(y))continue;
            M mask{},z{};
            for(int x:row){
                if(x!=y)mask.add(label[x][y]);
                else if(a*b%2)mask.add(x);
            }
            z.add(y);
            int c=reduce(mask,z);
            if(c==q){
                if(dim==14)return slow();
                kernel[dim++]=z;
            }else{
                pivot[c]=true;
                basis[c]=mask;
                combination[c]=z;
            }
        }
        largest_kernel=std::max(largest_kernel,dim);
        if(solve(-1,inf))return true;
        if(a*b%2)return false;
        if(inf){
            for(int c=0;c<q;c++)if(!inside.test(c)&&solve(c,true))return true;
        }else{
            for(int c:row)if(solve(c,false))return true;
        }
        return false;
    }



    // Extra solvability test only for the 89-label quotient.
    // Unknowns are the finite letters outside the row set.
    // With no infinite row, bits 0..8 choose a shared row, 9..17
    // also include infinity, and 18..26 delete at the infinite column.
    // With an infinite row use bits 90..98 for sharing, and each
    // allowed finite letter as a deleted-edge target.
    template<bool inf> bool possible()const{
        using Row=std::conditional_t<inf,Pair,Word>;
        Word ignore=0;
        for(int x:row)ignore|=bit(x);
        if(!inf)ignore|=bit(89);
        Word allowed=(bit(90)-1)^ignore;
        Word e[89];
        Word good;
        if constexpr(inf)good=allowed|(bit(99)-bit(90));
        else good=bit(27)-1;
        for(int c=0;c<89;c++){
            Word x=0;
            for(int i=0;i<9;i++)x|=edge[row[i]][c];
            e[c]=x&allowed;
        }
        Word rhs[89];
        if constexpr(inf){
           for(int c=0;c<89;c++)rhs[c]=good^(allowed&bit(c));
        }else{
           for(int c=0;c<89;c++)rhs[c]=good;
           for(int i=0;i<9;i++)rhs[row[i]]^=(bit(27)-bit(9))^bit(18+i);
        }
        for(int i=0;i<9;i++)for(int j=0;j<i;j++){
           int c=label[row[i]][row[j]];
           if constexpr(inf)rhs[c]^=bit(90+i)|bit(90+j);
           else rhs[c]^=(bit(i)|bit(j))*513;
        }
        Row basis[90];
        Word have=0;
        for(int c=0;c<89;c++){
            Word mask=e[c];
            Word alt=rhs[c];
            if constexpr(!inf)mask|=alt<<89;
            for(;;){
                Word x=inf?mask:mask&(bit(89)-1);
                if(!x){
                    if constexpr(!inf)alt=mask>>89;
                    good&=~alt;
                    if(!good)return false;
                    break;
                }
                Word p=x&-x;
                int j=U(x)?std::countr_zero(U(x)):64+std::countr_zero(U(x>>64));
                if(!(have&p)){
                    have|=p;
                    if constexpr(inf)basis[j]={mask,alt};
                    else basis[j]=mask;
                    break;
                }
                if constexpr(inf){mask^=basis[j].u;alt^=basis[j].w;}
                else mask^=basis[j];
            }
        }
        return true;
    }
    template<int K> bool normalized()const{
        int gap=q-row[K-1];
        for(int i=1;i<order;i++){
            // Sort the nonzero image by a network of compare-exchanges.
            int z[K-1];
            for(int j=1;j<K;j++)z[j-1]=action[i][row[j]];
            for(int j=1;j<K-1;j++){
                for(int l=j;l>=1;l--){
                    int x=std::min(z[l-1],z[l]);
                    z[l]=std::max(z[l-1],z[l]);z[l-1]=x;
                }
            }
            if(z[0]>gap||q-z[K-2]>gap)return false;
            for(int j=1;j<K-1;j++)if(z[j]-z[j-1]>gap)return false;
        }
        return true;
    }
    template<int K> void rows(int j,int largest){
        if(j==K){
            if(!normalized<K>())return;
            if constexpr(K!=A)row[A-1]=q;
            if constexpr(A==9){
                if(!possible<K==8>()){
                    screened++; visited++; return;
                }
            }
            require(!projection(),"rainbow projection");
            return;
        }
        for(int x=row[j-1]+1;x<=q-(K-j);x++){
            int gap=std::max(largest,x-row[j-1]);
            if(x+gap>q)break;
            if(j==2&&x%modulus!=residue)continue;
            row[j]=x;
            rows<K>(j+1,gap);
        }
    }

    void run(){
        row[0]=0;
        rows<A>(1,0);
        auto finite=visited;
        rows<A-1>(1,0);
        printf("a=%d b=%d slice=%d/%d finite=%lld infinity=%lld screened=%lld exact=%lld\n",
            A,b,residue,modulus,finite,visited-finite,screened,slow_calls);
        fflush(stdout);
    }
};
template<int A> void midpoint(int width){
    a=A;int m=a*width;
    int r=m-1+m%2,s[N]{};
    for(int i=1;i<=r/2;i++)s[i]=(r-i)*(r+1)/2%r;
    build(width,1,s);
    Check<A> check;
    for(int i=0;i<A;i++)check.row[i]=i;
    require(check.projection()&&check.slow(),"midpoint projection");
    if constexpr(A==9){
        init9();
        require(check.template possible<false>(),"solvability test");
        // Rows and columns have different sizes. Test both
        // representations on sample rows.
        std::mt19937 rng(7611);
        std::array<int,89> letters;
        std::iota(letters.begin(),letters.end(),0);
        for(int t=0;t<400;t++){
            for(int i=0;i<9;i++)std::swap(letters[i],letters[i+rng()%(89-i)]);
            std::copy_n(letters.begin(),9,check.row.begin());
            if(t%2)check.row.back()=89;
            bool exists=check.projection();
            bool early=t%2?check.template possible<true>():check.template possible<false>();
            require(!exists||early,"sampled screening");
            require(exists==check.slow(),"exact cover control");
        }
    }
}

int number(const char* x){
    char *end=nullptr;
    auto t=std::strtol(x,&end,10);
    require(*x&&!*end&&t>=0&&t<=128,"integer argument");
    return static_cast<int>(t);
}
}
int main(int argc,char **argv){
    bool quick=argc==2&&std::strcmp(argv[1],"--quick")==0;
    require(argc==1||argc==3||quick,"usage: wide [--quick | residue modulus]");
    if(argc==3){
        residue=number(argv[1]);modulus=number(argv[2]);
        require(residue<modulus&&modulus<=32,"slice");
    }
    midpoint<6>(7);
    midpoint<7>(9);
    midpoint<8>(9);
    midpoint<9>(10);
    int completed=0;
    for(int side=6;side<=9;side++){
        int last=side==6?20:side==7?14:side==8?12:10;
        for(int width=side+1;width<=last;width++){
            int f,s[N]{};
            require(std::scanf("%d%d%d",&a,&b,&f)==3&&a==side&&b==width,"ordered dimensions");
            int m=a*b,r=m-1+m%2;
            for(int j=1;j<=r/2;j++)require(std::scanf("%d",s+j)==1,"offset");
            build(b,f,s);
            completed++;
            if(quick)continue;
            visited=solutions=largest_kernel=slow_calls=screened=0;
            if(a==6)Check<6>{}.run();
            if(a==7)Check<7>{}.run();
            if(a==8)Check<8>{}.run();
            if(a==9){init9();Check<9>{}.run();}
        }
    }
    char extra;
    require(completed==26&&std::scanf(" %c",&extra)==EOF,"complete data");
    if(quick)std::puts("Passed controls and 26 starter checks. No full enumeration requested.");
    else std::printf("Passed all 26 exclusions for slice %d of %d (zero-based)\n",residue,modulus);
}
