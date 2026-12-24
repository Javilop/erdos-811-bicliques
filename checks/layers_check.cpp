/*
 * Rainbow projections in symmetric idempotent Latin squares on
 * F_27 and on F_27 x F_3. Use a compiler with unsigned __int128.
 * c++ -O3 -std=c++20 layers_check.cpp -o layers
 * ./layers
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {
using Bits = unsigned __int128;
using Side = std::array<int,9>;
constexpr int Q = 81, N = 82, K = 9;
constexpr Bits bit(int x) { return Bits(1) << x; }

void require(bool ok, const char* message) {
    if (!ok) {
        std::fprintf(stderr,"Failed check for %s\n",message);
        std::exit(EXIT_FAILURE);
    }
}

// Encode a+bT+cT^2 as a+3b+9c for base-three digits a,b,c.
// A fourth digit gives the coordinate on F_3 in F_27 x F_3.
int add(int x, int y) {
    int answer=0;
    for (int d=1; d<=27; d*=3) answer += d*((x/d + y/d)%3);
    return answer;
}

int multiply(int x, int y) {
    // T^3 = T+1 in F_27.
    int result=0;
    for (int i=0; i<3; ++i) {
        for (int j=0; j<y%3; ++j) result=add(result,x);
        x=add((3*x)%27,4*(x/9));
        y/=3;
    }
    return result;
}

std::vector<int> squares;
int scaled[13][27], difference[27][27];
Bits flag[N], colour[N][N], inverse[N][N], columns[N], neighbourhood[N], footprint[N];
std::uint8_t code[N][N];
Side row{};
std::vector<Side> normal[K+1], subsets[K+1];

int least(Bits x) {
    using U = std::uint64_t;
    return U(x) ? std::countr_zero(U(x)) : 64+std::countr_zero(U(x>>64));
}

int size(Bits x) {
    using U = std::uint64_t;
    return std::popcount(U(x))+std::popcount(U(x>>64));
}

void field() {
    for (int x=1; x<27; ++x) squares.push_back(multiply(x,x));
    std::sort(squares.begin(),squares.end());
    squares.erase(std::unique(squares.begin(),squares.end()),squares.end());
    require(squares.size()==13 && squares[0]==1 && squares[1]!=2,"squares");
    for (int i=0; i<13; ++i) for (int x=0; x<27; ++x)
        scaled[i][x]=multiply(squares[i],x);
    for (int x=0; x<27; ++x) for (int y=0; y<27; ++y)
        difference[x][y]=add(x,add(y,y));
    for (int i=0; i<N; ++i) flag[i]=bit(i);
    int power=1;
    for(int i=0;i<13;i++)power=multiply(power,10);
    require(power==2,"nonsquare T^2+1");
}


// u = 9 gives T^2. The control u = 1 gives the midpoint square.
void build(int u) {
    for(auto& line:inverse)for(auto& x:line)x=0;
    for(int x=0;x<N;x++)for(int y=0;y<N;y++){
      int t;
      if(x==Q||y==Q||x==y)t=std::min(x,y);
      else if(x/27!=y/27)t=add(add(x,y),add(x,y));
      else{
         int i=x%27,j=y%27,d=difference[j][i];
         if(std::find(squares.begin(),squares.end(),d)==squares.end()){std::swap(i,j);d=difference[j][i];}
         t=difference[i][multiply(u,d)]+27*(x/27);
      }
      code[x][y]=t;
      if(t==Q){colour[x][y]=0;continue;}
      inverse[x][t]|=flag[y];
      colour[x][y]=flag[t];
    }
    for(int x=0;x<N;x++){
       require(code[x][x]==x,"diagonal");
       Bits seen=0;
       for(int y=0;y<N;y++)if(x!=y){
          require(code[x][y]==code[y][x],"symmetry");
          require(!(seen&colour[x][y]),"proper");
          seen|=colour[x][y];
       }
       require(seen==bit(Q)-1,"full");
    }
}
// Disjoint column sets must cover every remaining colour. The
// search branches on a colour of small residual support.

bool search(Bits avail,Bits left,int k){
    if(!k)return left==0;
    if(size(avail)<k)return false;
    int best=99;
    Bits cand=0;
    for(Bits u=left;u;u&=u-1){
        Bits v=columns[least(u)]&avail;
        int n=size(v);
        if(n<best){best=n;cand=v;if(n<=1)break;}
    }
    for(Bits w=cand;w;w&=w-1){
       int y=least(w);
       if(search(avail&neighbourhood[y],left^footprint[y],k-1))return true;
    }
    return false;
}
bool detect_small(int p,int q,int r){
    int a[3]={p,q,r};
    Bits avail=bit(27)-1;
    if(r==Q)avail&=~(bit(p)|bit(q));
    else avail|=bit(Q);
    for(int c=0;c<27;c++)columns[c]=0;
    for(Bits t=avail;t;t&=t-1){
        int y=least(t);
        footprint[y]=0;
        for(int x:a){
            int c=code[x][y];
            require(c<27,"first layer closed");
            footprint[y]|=bit(c);
            columns[c]|=bit(y);
        }
        require(size(footprint[y])==3,"small column size");
    }
    for(Bits t=avail;t;t&=t-1){
        int y=least(t);
        neighbourhood[y]=0;
        for(Bits v=avail;v;v&=v-1){
            int z=least(v);
            if(!(footprint[y]&footprint[z]))neighbourhood[y]|=bit(z);
        }
    }
    return search(avail,bit(27)-1,9);
}

bool detect(bool inf){
    Bits avail=bit(Q)-1;
    if(inf)for(int x:row)avail&=~bit(x);
    for(int c=0;c<Q;c++){
       Bits used=0;
       for(int x:row)used|=inverse[x][c];
       columns[c]=used;
    }
    for(int y=0;y<Q;y++){
       Bits z=0,m=0;
       for(int x:row){z|=columns[code[x][y]];m|=colour[x][y];}
       if(avail&bit(y))require(size(m)==9,"large column size");
       neighbourhood[y]=~z;
       footprint[y]=m;
    }
    return search(avail,bit(Q)-1,9);
}

// Retain a minimum binary mask among translates containing 0 and
// their square multiples. The first entry of side is already 0.
bool reduced(const Side& side, int n) {
    std::uint32_t mask=0;
    for (int i=0; i<n; ++i) mask|=1U<<side[i];
    for (int j=0; j<n; ++j) for (int k=0; k<13; ++k) {
        std::uint32_t t=0;
        for (int i=0; i<n; ++i) t|=1U<<scaled[k][difference[side[i]][side[j]]];
        if (t<mask) return false;
    }
    return true;
}

void make(Side& sub, int count, int begin, int n, bool sym) {
    if (count==n) {
        if (!sym) subsets[n].push_back(sub);
        else if (reduced(sub,n)) normal[n].push_back(sub);
        return;
    }
    for (int x=begin; x<=27-(n-count); ++x) {
        sub[count]=x;
        make(sub,count+1,x+1,n,sym);
    }
}


// The second layer uses translation only. The first layer uses
// independent translation and chooses the common square multiplier.
std::vector<Side> reducedSecond[5];
void setup(){
    Side tmp{};
    for(int n=0;n<=4;n++){
       make(tmp,0,0,n,false);
       for(auto a:subsets[n]){
          if(a[0]!=0&&n>0)continue;
          int l=0;
          for(int i=0;i<n;i++)l|=1<<a[i];
          bool smallest=true;
          for(int j=0;j<n;j++){
             int r=0;
             for(int i=0;i<n;i++)r|=1<<difference[a[i]][a[j]];
             if(r<l)smallest=false;
          }
          if(smallest)reducedSecond[n].push_back(a);
       }
    }
    for(int n=3;n<=8;n++){
       tmp[0]=0;
       make(tmp,1,1,n,true);
    }
}
void run(){
   int triples=0;
   for(int x=0;x<26;x++)for(int y=x+1;y<27;y++)for(int z=y+1;z<=27;z++){
      require(!detect_small(x,y,z==27?Q:z),"K3,9 projection");
      ++triples;
   }
   require(triples==3276,"small list count");
   std::puts("Passed 3276 triples for K3,9");
   long long count=0;
   for(int finite=8;finite<=9;finite++){
     if(finite==8)row[8]=81;
     for(int i=3;i<=8;i++)for(int j=0;j<=4;j++){
       int k=finite-i-j;
       if(k<0||i<j||j<k||(finite==9&&i!=3))continue;
       for(auto a:normal[i]){
         for(int m=0;m<i;m++)row[m]=a[m];
         for(auto b:reducedSecond[j]){
           for(int m=0;m<j;m++)row[i+m]=b[m]+27;
           for(auto c:subsets[k]){
             for(int m=0;m<k;m++)row[i+j+m]=c[m]+54;
             count++;
             require(!detect(finite==8),"K9,9 projection");
           }
         }
       }
       std::printf("Profile %d %d %d, cumulative lists %lld\n",i,j,k,count);
     }
     require(count==(finite==8?938538:4018563),"large list count");
   }
   std::puts("Passed 4018563 lists for K9,9");
}

void controls(){
    build(1);
    require(detect_small(0,1,2),"midpoint K3,9");
    for(int i=0;i<9;i++)row[i]=i;
    require(detect(false),"midpoint K9,9");
    row={0,1,2,27,28,29,54,55,Q};
    require(detect(true),"midpoint with infinity");
    for(int y=0;y<9;y++){
       footprint[y]=(bit(9)-1)<<(9*y);
       neighbourhood[y]=(bit(9)-1)^bit(y);
       for(int c=0;c<9;c++)columns[9*y+c]=bit(y);
    }
    require(search(bit(9)-1,bit(Q)-1,9),"artificial cover");
    // Duplicate the last column in place of the first.
    footprint[0]=footprint[8];
    neighbourhood[0]=(bit(9)-1)^bit(0)^bit(8);
    neighbourhood[8]=neighbourhood[0];
    for(int c=0;c<9;c++){
       columns[c]=0;
       columns[72+c]|=bit(0);
    }
    require(!search(bit(9)-1,bit(Q)-1,9),"artificial missing colour");
}
}

int main(){
    field();
    controls();
    build(9);
    setup();
    run();
}
