/*
 * Three odd products. Requires C++20 with unsigned __int128.
 * ./odd_bases < odd_bases.txt
 * ./odd_bases --quick < odd_bases.txt    runs controls and checks the data
 * ./odd_bases i n < odd_bases.txt       runs one of n slices, 0 <= i < n
 */
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <vector>

namespace {
using U = std::uint64_t;
using W = __uint128_t;
inline W bit(int i) { return W(1)<<i; }
inline int low(W x) {
    return U(x) ? std::countr_zero(U(x)) : 64+std::countr_zero(U(x>>64));
}
inline int card(W x) {
    return std::popcount(U(x))+std::popcount(U(x>>64));
}
inline int parity(W x) {
    return std::popcount(U(x)^U(x>>64))&1;
}

void check(bool ok, const char* message) {
    if (!ok) {
        std::fprintf(stderr,"Failed check for %s\n",message);
        std::exit(EXIT_FAILURE);
    }
}

int a,b,q,m,n,u,s[64],row[9],residue=0,modulus=1;
int action[128][128];
std::vector<int> powers;
unsigned char code[128][128];
W inv[128][128],full;
long long visits,forced,large,first_sets;
int maxdim;

// Letters and labels use base q in the layered case. The final index
// m denotes infinity. Every row x has the same label x on the diagonal
// and at infinity, except for the undefined infinity-infinity entry.
void build() {
    m=a*b;
    n=m+1;
    check((m==q || m==3*q) && n<128 && q%2==1,"dimensions");
    check(0<u && u<q && std::gcd(q,u)==1,"multiplier");
    for (int j=1;j<=q/2;j++) check(s[j]>0 && s[j]<q,"offset range");
    full=bit(m)-1;
    powers.clear();
    int z=1;
    do {
        for (int j=0;j<q;j++) action[powers.size()][j]=j*z%q;
        powers.push_back(z);
        z=z*u%q;
    } while (z!=1);
    for (int i=0;i<n;i++) for (int j=0;j<n;j++) {
        int c,x=i%q,y=j%q,h=i/q,k=j/q;
        if (i==m || j==m || i==j) c=std::min(i,j);
        else if (h==k) {
            int r=(q+y-x)%q;
            if (r>q/2) { r=q-r; std::swap(x,y); }
            c=h*q+(x+q-s[r])%q;
        } else c=(3-h-k)*q+(2*q-x-y)%q;
        code[i][j]=c;
        inv[i][j]=0;
    }
    auto scale=[](int x) { return x==m ? m : (x/q)*q+(x%q)*u%q; };
    for (int i=0;i<n;i++) {
        W seen=0;
        for (int j=0;j<n;j++) {
            int c=code[i][j];
            check(c==code[j][i] && scale(c)==code[scale(i)][scale(j)],"symmetry");
            inv[i][c]|=bit(j);
            if (i!=j) {
                check(c<m && !(seen&bit(c)),"proper");
                seen|=bit(c);
            }
        }
        check(seen==full,"complete");
    }
}

// One equation per label. Its support is the set of available
// columns having this label at one of the selected rows.
W support[128];
bool decoded(W selected) {
    if (card(selected)!=b) return false;
    W seen=0;
    for (W r=selected;r;r&=r-1) for (int k=0;k<a;k++) {
        int c=code[row[k]][low(r)];
        check(c<m && !(seen&bit(c)),"decoded entries");
        seen|=bit(c);
    }
    check(seen==full,"full cover");
    return true;
}

bool exact(W avail,W left,W selected) {
    if (!left) return decoded(selected);
    W choose=0;
    int best=n+1;
    for (W x=left;x;x&=x-1) {
        W candidates=avail&support[low(x)];
        int h=card(candidates);
        if (!h) return false;
        if (h<best) {
            best=h;
            choose=candidates;
            if (h==1) break;
        }
    }
    for (W y=choose;y;y&=y-1) {
        int i=low(y);
        W hit=0,used=0;
        for (int j=0;j<a;j++) {
            int c=code[row[j]][i];
            hit|=support[c];
            used|=bit(c);
        }
        if (exact(avail&~hit,left^used,selected|bit(i))) return true;
    }
    return false;
}

// If infinity is required in the columns, it covers precisely the row
// labels. Eliminate all finite columns meeting these labels at once.
bool forced_infinity() {
    forced++;
    W avail=full,left=full;
    for (int i=0;i<a;i++) {
        int x=row[i];
        left^=bit(x);
        for (int j=0;j<a;j++) avail&=~inv[x][row[j]];
    }
    if (card(avail)<b-1) return false;
    for (W r=left;r;r&=r-1) {
        int c=low(r);
        W mask=0;
        for (int i=0;i<a;i++) mask|=inv[row[i]][c];
        if (!(mask&avail)) return false;
        support[c]=mask;
    }
    return exact(avail,left,bit(m));
}

// Gaussian elimination on the augmented system. The bit at position
// n carries the right-hand side. With large nullity use exact cover.
bool projection(bool force_exact=false) {
    W avail=bit(n)-1;
    if (row[a-1]==m) for (int i=0;i<a;i++) avail^=bit(row[i]);
    W basis[128],pivots=0;
    for (int j=0;j<m;j++) {
        W eq=0;
        for (int h=0;h<a;h++) eq|=inv[row[h]][j];
        support[j]=eq&avail;
        if (force_exact) continue;
        eq=support[j]|bit(n);
        while (eq) {
            int i=low(eq);
            if (i==n) return false;
            if (!(pivots&bit(i))) {
                basis[i]=eq;
                pivots|=bit(i);
                break;
            }
            eq^=basis[i];
        }
    }
    W vars=avail&~pivots;
    int dim=card(vars);
    maxdim=std::max(maxdim,dim);
    if (dim>11 || force_exact) {
        large++;
        return exact(avail,full,0);
    }
    int ix[128],count=0;
    for (W t=pivots;t;t&=t-1) ix[count++]=low(t);
    auto solve=[&](W init) {
        W x=init;
        for (int j=count;j>0;j--) {
            int k=ix[j-1];
            x|=W(parity(basis[k]&x))<<k;
        }
        return x;
    };
    W z=solve(bit(n))^bit(n),ker[11];
    int ki=0;
    for (W t=vars;t;t&=t-1) ker[ki++]=solve(t&-t);
    for (unsigned j=0;;j++) {
        if (decoded(z)) return true;
        if (j+1==(1U<<dim)) return false;
        z^=ker[std::countr_zero(j+1)];
    }
}

// The single-layer case. Any list is equivalent to one starting after
// a largest cyclic gap among all multiplier images. Allow ties.
template<int K> bool normalized() {
    const int gap=q-row[K-1];
    for (std::size_t i=1;i<powers.size();i++) {
        int z[K-1];
        for (int j=1;j<K;j++) z[j-1]=action[i][row[j]];
        for (int j=1;j<K-1;j++) for (int l=j;l>=1;l--) {
            int x=std::min(z[l-1],z[l]);
            z[l]=std::max(z[l-1],z[l]);
            z[l-1]=x;
        }
        if (z[0]>gap || q-z[K-2]>gap) return false;
        for (int j=1;j<K-1;j++) if (z[j]-z[j-1]>gap) return false;
    }
    return true;
}
template<int K> void single(int i,int gap) {
    if (i==K) {
        if (!normalized<K>()) return;
        if constexpr (K==6) row[6]=m;
        visits++;
        check(!projection(),"single-layer projection");
        return;
    }
    for (int x=row[i-1]+1;x<=q-(K-i);x++) {
        int next=std::max(gap,x-row[i-1]);
        if (x+next>q) break;
        if (i==2 && x%modulus!=residue) continue;
        row[i]=x;
        single<K>(i+1,next);
    }
}

// Use the minimum binary mask under translations, and optionally
// under the common multiplier too. A smallest nonempty mask contains 0.
struct Sub { U mask,key; };
std::vector<Sub> second[5],third[4];
U minmask(U t,bool mul) {
    U best=t;
    for (U r=t;r;r&=r-1) {
        int y=std::countr_zero(r);
        for (int h:powers) {
            U v=0;
            for (U x=t;x;x&=x-1) v|=U(1)<<((std::countr_zero(x)+q-y)*h%q);
            best=std::min(best,v);
            if (!mul) break;
        }
    }
    return best;
}
void make(int k,int i,int begin,U mask) {
    if (i==k) {
        U key=minmask(mask,true);
        if (mask==minmask(mask,false)) second[k].push_back({mask,key});
        if (k<=3) third[k].push_back({mask,key});
        return;
    }
    for (int j=begin;j<=q+i-k;j++) make(k,i+1,j+1,mask|(U(1)<<j));
}
void put(int i,int h,U mask) {
    for (;mask;mask&=mask-1) row[i++]=q*h+std::countr_zero(mask);
}
bool possible(int d,int e,int f,bool inf,int v) {
    int r[3]={d,e,f};
    for (int x=0;x<=b-v;x++) for (int y=0;y<=b-v-x;y++) {
        int t[3]={x,y,b-v-x-y};
        bool ok=true;
        for (int j=0;j<3;j++) {
            int p=(j+1)%3,k=(j+2)%3;
            if ((r[j]+int(inf))*t[j]+v*r[j]+r[p]*t[k]+r[k]*t[p]!=q) ok=false;
        }
        if (ok) return true;
    }
    return false;
}
void initial(int d,int e,int f,int i,int start,U mask,bool force) {
    if (i<d) {
        for (int j=start;j<=q-d+i;j++)
            initial(d,e,f,i+1,j+1,mask|(U(1)<<j),force);
        return;
    }
    if (minmask(mask,true)!=mask) return;
    if (first_sets++%modulus!=residue) return;
    put(0,0,mask);
    for (auto v:second[e]) {
        if (d==e && v.key<mask) continue;
        put(d,1,v.mask);
        for (auto w:third[f]) {
            if (e==f && w.key<v.key) continue;
            put(d+e,2,w.mask);
            visits++;
            check(!(force ? forced_infinity() : projection()),"layered projection");
        }
    }
}
void layers() {
    for (int i=0;i<=a/2;i++) {
        second[i].clear();
        if (i<=3) third[i].clear();
        make(i,0,0,0);
    }
    for (int r=a;r>=a-1;r--) {
        if (r<a) row[r]=m;
        for (int d=r;d>=(r+2)/3;d--) for (int e=(r-d+1)/2;e<=std::min(d,r-d);e++) {
            int f=r-d-e;
            bool without=possible(d,e,f,r<a,0);
            if (!without && (r<a || !possible(d,e,f,false,1))) continue;
            initial(d,e,f,1,1,1,!without);
            std::printf("a=%d b=%d profile %d %d %d cumulative %lld\n",a,b,d,e,f,visits);
            std::fflush(stdout);
        }
    }
}

void controls() {
    for (int t:{33,35,99,119}) {
        q=t;
        a=t==33 || t==99 ? 9 : 7;
        b=(q<64 ? 3*q : q)/a;
        u=1;
        for (int j=1;j<=q/2;j++) s[j]=(q-j)*(q+1)/2%q;
        build();
        for (int j=0;j<a;j++) row[j]=q==33 ? q*(j/3)+j%3 : j;
        check(projection() && projection(true),"midpoint");
        if (q==99) {
            for (int j=0;j<a;j++) row[j]=11*j;
            check(forced_infinity() && projection(),"required infinity");
        }
    }
}
void samples() {
    std::mt19937 rng(1143);
    int letters[128];
    std::iota(letters,letters+n,0);
    for (int i=0;i<60;i++) {
        for (int j=0;j<a;j++) std::swap(letters[j],letters[j+rng()%(n-j)]);
        std::copy_n(letters,a,row);
        std::sort(row,row+a);
        check(projection()==projection(true),"sample comparison");
    }
}
int number(const char* x) {
    char* end=nullptr;
    auto t=std::strtol(x,&end,10);
    check(*x && !*end && t>=0 && t<=64,"integer argument");
    return static_cast<int>(t);
}
}
int main(int argc,char** argv) {
    bool quick=argc==2 && std::strcmp(argv[1],"--quick")==0;
    check(argc==1 || argc==3 || quick,"command line");
    if (argc==3) {
        residue=number(argv[1]);
        modulus=number(argv[2]);
        check(residue<modulus,"slice");
    }
    controls();
    int cases[][3]={{7,15,35},{7,17,119},{9,11,33}};
    for (auto& t:cases) {
        check(std::scanf("%d%d%d%d",&a,&b,&q,&u)==4,"header");
        check(a==t[0] && b==t[1] && q==t[2],"case order");
        for (int j=1;j<=q/2;j++) check(std::scanf("%d",s+j)==1,"offset");
        build();
        samples();
        if (quick) continue;
        visits=forced=large=first_sets=maxdim=0;
        if (q==m) {
            row[0]=0;
            single<7>(1,0);
            single<6>(1,0);
        } else layers();
        std::printf("a=%d b=%d slice=%d/%d lists=%lld forced=%lld large=%lld maxdim=%d\n",
                    a,b,residue,modulus,visits,forced,large,maxdim);
        std::fflush(stdout);
    }
    char extra;
    check(std::scanf(" %c",&extra)==EOF,"end of data");
    if (quick) std::puts("Passed controls and data checks only");
    else std::printf("All three odd bases passed for slice %d of %d (zero-based)\n",residue,modulus);
}
