// Second verification of the K(4,5) certificate. C++20. No search data used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

constexpr int n=20, star=18, h=18, last=19;
using U=std::uint32_t;
using Count=std::uint64_t;
constexpr U all=((U(1)<<n)-1) ^ (U(1)<<star);
using Rows=std::array<std::array<int,n>,n>;

void check(bool v) {
    if (!v) std::abort();
}

int pack(int r,int x,int y) {
    return 9*r + 3*((6+y)%3) + ((6+x)%3);
}

int colour(int p,int q) {
    if (p==q) return star;
    if (p>q) std::swap(p,q);
    if (q==star || p==star) return p==star ? q : p;
    int r=p/9, x=p%3, y=p/3%3;
    if (q==last) return pack(r,x+1,y);
    int s=q/9, u=q%3, v=q/3%3;
    if (y!=v) return pack(1^(r^s),2-x-u,-y-v);
    if (r==s) return pack(1-r,1-x-u,y);
    if (x==u) return last;
    return pack(u==(x+1)%3 ? r : s,-x-u,y);
}

int main() {
    Rows T{};
    for (int i=0;i<n;++i) {
        U seen=0;
        for (int j=0;j<n;++j) {
            int c=T[i][j]=colour(i,j);
            check(c>=0 && c<n && c==colour(j,i));
            check((c==star)==(i==j));
            seen|=U(1)<<c;
            std::putchar('a'+c);
        }
        check(seen==((U(1)<<n)-1));
        std::putchar('\n');
    }
    Count pairs=0, shared=0, in_rows=0, in_cols=0, failures=0;
    Count shared_h=0, near=0, linked=0;
    U bad[n]={};
    for (int a=0;a<n;++a) for (int b=0;b<a;++b)
    for (int c=0;c<b;++c) for (int d=0;d<c;++d) {
        const std::array<int,4> I={a,b,c,d};
        U row=(U(1)<<a)|(U(1)<<b)|(U(1)<<c)|(U(1)<<d);
        U masks[n];
        for (int y=0;y<n;++y) {
            masks[y]=0;
            for (int x:I) if (x!=y) masks[y]|=U(1)<<T[x][y];
        }
        for (int i=0;i<n;++i) for (int j=0;j<i;++j)
        for (int k=0;k<j;++k) for (int l=0;l<k;++l)
        for (int m=0;m<l;++m) {
            ++pairs;
            U col=(U(1)<<i)|(U(1)<<j)|(U(1)<<k)|(U(1)<<l)|(U(1)<<m);
            int common=std::popcount(row&col);
            if (common>1) continue;
            bool inI=(row>>h)&1, inJ=(col>>h)&1;
            if (common==1) ++shared;
            else if (inI) ++in_rows;
            else if (inJ) ++in_cols;
            else continue;
            U covered=masks[i]|masks[j]|masks[k]|masks[l]|masks[m];
            if (inI && inJ) {
                ++shared_h;
                // With a shared h, two changes can replace colour x on
                // one exterior edge by h and the diagonal h by colour y.
                U miss=all^covered;
                if (std::popcount(miss)==1) {
                    ++near;
                    int y=std::countr_zero(miss);
                    std::array<int,20> count{};
                    for (int p:I) for (int q:{i,j,k,l,m}) ++count[T[p][q]];
                    for (int x=0;x<n;++x) if (count[x]==2 && ((row|col)>>x&1)) {
                        ++linked;
                        bad[x]|=U(1)<<y;
                        if (x==last || y==last || x/3==y/3 || (x%9==y%9)) ++failures;
                    }
                }
            }
            if (covered!=all) continue;
            // A single shared index has already omitted its diagonal.
            if (common==1) {++failures; continue;}
            // In disjoint sides, delete each eligible position separately.
            std::array<int,20> count{};
            for (int x:I) for (int y:{i,j,k,l,m}) ++count[T[x][y]];
            for (int x:I) for (int y:{i,j,k,l,m})
                if ((x==h || y==h) && count[T[x][y]]==2) ++failures;
        }
    }
    std::printf("All pairs %llu, shared %llu, h in rows %llu, h in columns %llu, failures %llu\n",
        (unsigned long long)pairs,(unsigned long long)shared,
        (unsigned long long)in_rows,(unsigned long long)in_cols,
        (unsigned long long)failures);
    int forbidden=0;
    for (U v:bad) forbidden+=std::popcount(v);
    std::printf("Shared h %llu, near %llu, linked %llu, distinct ordered pairs %d\n",
        (unsigned long long)shared_h,(unsigned long long)near,(unsigned long long)linked,forbidden);
    check(pairs==Count(4845)*15504 && failures==0);
    check(shared==35271600 && in_rows==4232592 && in_cols==5290740);
    check(shared_h==1763580 && linked==864 && near==2268 && forbidden==252);
}
