#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;
void require(bool v){if(!v)abort();}
int val(char c){int p=string("0123456789ab").find(c);require(p>=0);return p;}
int main(){
  string l[12];for(auto& r:l){cin>>r;require(r.size()==12);}
  for(int d:{2,4,6}){
    int w=12*d,n=w+1;
    vector<vector<int>> E(n,vector<int>(n)), M(E);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)
      E[i][j]=E[j][i]=1<<(i==w?3:val(l[i/d][j/d]));
    int c=0,offset[12]={};
    for(string z:{"01","12","47","5b","56","0b","29","78","68","49","3a"}){
      if(c==3)c++;
      int a=val(z[0]),b=val(z[1]);
      for(int k=0;k<d/2;k++){
        int i=a*d+offset[a]++,j=b*d+offset[b]++;
        require(E[i][j]==(1<<c));
        E[i][j]=E[j][i]=8;M[i][j]=M[j][i]=1;
        E[i][w]=E[w][i]=E[j][w]=E[w][j]=1<<c;
      }c++;
    }
    for(auto &row:E)for(int c=0;c<12;c++) require(count(row.begin(),row.end(),1<<c)==d);
    long long hist[3][2]={};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
      struct data_b{int m,y,u;};
      vector<data_b> V;
      for(int b=0;b<n;b++)if(b!=i&&b!=j&&b!=k){
        int m=E[i][b]|E[j][b]|E[k][b];
        if(popcount(unsigned(m))==3)V.push_back({m,b==w?1:0,M[i][b]+M[j][b]+M[k][b]});
      }
      auto count_col=[&](auto &self,int pos,int left,int seen,int y,int u)->void{
        if(!left){require(seen==4095&&u<=1);hist[y][u]++;return;}
        for(int p=pos;p<=int(V.size())-left;p++){
          auto [m,z,t]=V[p];if((seen&m)==0)
            self(self,p+1,left-1,seen|m,y+z,u+t);
        }
      };
      count_col(count_col,0,4,0,i==w?2:0,0);
    }
    require(hist[0][0]==0);
    cout<<"d "<<d<<" ordinary "<<hist[0][1]<<" star degree 3 w/o and with matching "<<hist[1][0]<<' '<<hist[1][1]<<" star degree 4 "<<hist[2][0]<<' '<<hist[2][1]<<endl;
    long long d6=1;for(int z=0;z<6;z++)d6*=d;
    long long d5=d6/d,d4=d5/d;
    require(4*hist[0][1]==440*d6-200*d5+15*d4);
    require(8*hist[1][0]==130*d6-110*d5);
    require(8*hist[1][1]==110*d5);
    require(16*hist[2][0]==160*d6-120*d5);
    require(16*hist[2][1]==90*d5);
    auto total=hist[0][1]+hist[1][0]+hist[1][1]+hist[2][0]+hist[2][1];
    require(8*total==1090*d6-415*d5+30*d4);
  }
}
