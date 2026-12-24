// An independent check. Test all 12! permutations without pruning the tree.
// g++ -O3 -std=c++20 verify.cpp -o verify && ./verify
#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
using Row = array<unsigned,12>;
using Sub = array<int,4>;
constexpr unsigned full = 4095;
void need(bool x) { if (!x) { fputs("verification failed\n",stderr); exit(1); } }
const string source[12]={
  "302417ab5986", "0318526ab479", "213096b4a758", "4803791625ba",
  "159738024a6b", "726983510ba4", "a6b105379842", "ba4621738095",
  "5ba240983617", "9475ab806321", "875b6a491230", "698ab4257103"
};
Row L[12], extra[2];
vector<Sub> sets[5];
unsigned bits(const Row& r,Sub z){
  return r[z[0]]|r[z[1]]|r[z[2]]|r[z[3]];
}
void setup(){
  for(int i=0;i<12;i++){
    unsigned seen=0;
    for(int j=0;j<12;j++){
      int c=string("0123456789ab").find(source[i][j]);
      need(0<=c&&c<12);
      L[i][j]=1u<<c;
      seen |= L[i][j];
      need(j>i||L[i][j]==L[j][i]);
    }
    need(seen==full&&L[i][i]==8);
  }
  for(unsigned s=0;s<=full;s++){
    int k=popcount(s);
    if(k<2||k>4)continue;
    Sub t{};int p=0;
    for(int i=0;i<12;i++)if(s>>i&1)t[p++]=i;
    while(p<4){t[p]=t[0];++p;}
    sets[k].push_back(t);
  }
  // The two halves of each group. This ordering is immaterial.
  string a="001b245287b4",b="6173a5989a36";
  int freq[12]={};
  for(int i=0;i<12;i++)for(int j=0;j<2;j++){
    int c=string("0123456789ab").find((j?b:a)[i]);
    need(0<=c&&c<12);
    extra[j][i]=1u<<c;
    freq[c]++;
  }
  for(int k:freq)need(k==2);
  for(int i=0;i<12;i++)for(int h=0;h<2;h++){
    unsigned s=extra[h][i];
    if(s==8)continue;
    int count=0;
    for(int j=0;j<12;j++)if(j!=i&&L[i][j]==s)
       count+=(extra[0][j]==s)+(extra[1][j]==s);
    need(count==1);
  }
}
struct Test{
  Sub pos;
  array<unsigned char,4096> banned{};
  int total=0;
};
vector<Test> todo;
void build(){
  for(int k:{3,4}){
    int tally=0;
    for(auto J:sets[k]){
      Test t{};t.pos=J;
      for(auto I:sets[12/k-1]){
        unsigned old=0;
        for(int p=0;p<12/k-1;p++)old|=bits(L[I[p]],J);
        if(popcount(old)!=12-k) continue;
        t.total+=t.banned[full^old]++==0;
        for(int b=0;b<(1<<k);b++){
          unsigned used=old;
          for(int p=0;p<k;p++) used|=extra[b>>p&1][J[p]];
          tally+=used==full;
        }
      }
      todo.push_back(t);
    }
    printf("extra vertex %d %d\n",k,tally);
    need(tally==(k==3?130:160));
  }
  sort(todo.begin(),todo.end(),[](auto&x,auto&y){return x.total>y.total;});
}
void permutations(){
  Row r;
  unsigned visited=0,passed=0;
  for(int i=0;i<12;i++)r[i]=1u<<i;
  do{
    visited++;
    bool ok=true;
    for(const auto& t:todo)if(t.banned[bits(r,t.pos)]){
      ok=false;break;
    }
    if(ok){
      passed++;
      need(find(L,L+12,r)!=L+12);
    }
  }while(next_permutation(r.begin(),r.end()));
  printf("permutations %u accepted %u\n",visited,passed);
  need(visited==479001600&&passed==12);
}
void corners(){
  int count[12][12][12]={};
  for(auto I:sets[2])for(auto J:sets[3]){
    unsigned inside=bits(L[I[0]],J)|bits(L[I[1]],J);
    if(popcount(inside)!=6)continue;
    for(int x=0;x<12;x++)for(int y=0;y<12;y++){
      unsigned m=inside|bits(L[x],J)|bits(L[y],I);
      if(popcount(m)!=11)continue;
      int c=countr_zero(full^m);
      count[x][y][c]++;
      count[y][x][c]++;
    }
  }
  int freq[21]={};
  for(int x=0;x<12;x++)for(int y=0;y<12;y++)for(int z=0;z<12;z++){
    int q=count[x][y][z];
    if(x==y||L[x][y]==(1u<<z))need(q==0);
    else if(z==3)need(q==20);
    else need(q==16||q==20);
    freq[q]++;
  }
  printf("corners %d %d %d\n",freq[0],freq[16],freq[20]);
  need(freq[0]==276&&freq[16]==660&&freq[20]==792);
}
int main(){
  setup();
  int hist[13]={};
  for(auto J:sets[4])for(auto I:sets[3]){
    hist[popcount(bits(L[I[0]],J)|bits(L[I[1]],J)|bits(L[I[2]],J))]++;
  }
  int goal[]={0,0,0,0,0,0,660,5940,30360,40260,25080,6600,0};
  need(equal(hist,hist+13,goal));
  puts("108900 rectangles checked");
  build();
  corners();
  fflush(stdout);
  permutations();
}
