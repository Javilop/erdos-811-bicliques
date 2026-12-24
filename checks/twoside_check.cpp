/*
 * Check every unordered pair of rows in each K_{2,b} starter.
 * c++ -O3 -std=c++20 twoside_check.cpp -o twoside_check
 * ./twoside_check < twoside_starters.txt
 */
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>

namespace {
constexpr int N=600;
int n,q,label[N][N],column[N][N];

void require(bool ok,const char* why){
    if(!ok){
        std::fprintf(stderr,"Check failed for %s\n",why);
        std::exit(EXIT_FAILURE);
    }
}
void setup(int width,const int *s){
    n=2*width;
    q=n-1;
    require(n<=N&&width>=2,"order");
    for(int x=0;x<n;x++){
        std::fill_n(label[x],n,-1);
        std::fill_n(column[x],q,-1);
    }
    auto assign=[](int x,int y,int c){
        require(x!=y&&label[x][y]<0,"edge coverage");
        require(column[x][c]<0&&column[y][c]<0,"proper colouring");
        label[x][y]=label[y][x]=c;
        column[x][c]=y;
        column[y][c]=x;
    };
    for(int c=0;c<q;c++){
        assign(c,q,c);
        for(int d=1;d<=q/2;d++){
            require(s[d]>0&&s[d]<q,"offset range");
            int x=(s[d]+c)%q;
            assign(x,(x+d)%q,c);
        }
    }
    for(int x=0;x<n;x++)for(int c=0;c<q;c++)
        require(column[x][c]>=0&&label[x][column[x][c]]==c,"row inverse");
}

int odd_cycles(int x,int y){
    bool seen[N]{};
    seen[label[x][y]]=true;
    int count=0;
    for(int c=0;c<q;c++)if(!seen[c]){
        int d=c,length=0;
        do{
            require(!seen[d],"permutation cycle");
            seen[d]=true;
            int z=column[x][d];
            d=label[y][z];
            require(d>=0&&d<q,"outside column");
            length++;
        }while(d!=c);
        require(length>=2,"fixed point");
        count+=length%2;
    }
    return count;
}

bool grouped(int width){
    int order=4*width+1;
    for(int r:{25,27}){
        int h=(order+r-1)/r;
        if(h%2==0)h++;
        if(order>(r-1)*h)return true;
    }
    return false;
}
void controls(){
    int midpoint[N]{};
    for(int d=1;d<=9;d++)midpoint[d]=(19-d)*10%19;
    setup(10,midpoint);
    require(odd_cycles(0,1)==0,"even cycles control");
    int first[]={0,3,18,8,13,7,10,2,6,15};
    setup(10,first);
    require(odd_cycles(0,1)>0&&odd_cycles(0,19)>0,"odd cycles control");
    require(grouped(6)&&!grouped(10)&&grouped(301),"case split");
}
}
int main(){
    controls();
    int cases=0;
    long long pairs=0;
    for(int b=10;b<=300;b++){
        if(grouped(b))continue;
        int index,s[N]{};
        require(std::scanf("%d",&index)==1&&index==b,"ordered cases");
        for(int d=1;d<b;d++)require(std::scanf("%d",s+d)==1,"offset");
        setup(b,s);
        int smallest=q;
        for(int x=0;x<n;x++)for(int y=0;y<x;y++){
            int odd=odd_cycles(x,y);
            require(odd>=2&&odd%2==0,"odd components");
            smallest=std::min(smallest,odd);
            pairs++;
        }
        cases++;
        std::printf("b=%d pairs=%d minimum odd cycles=%d\n",b,n*q/2,smallest);
        std::fflush(stdout);
    }
    char extra;
    require(std::scanf(" %c",&extra)==EOF&&cases==92,"all instances read");
    require(pairs==1913619,"total pairs");
    std::printf("Passed all %d exclusions and %lld unordered row pairs\n",cases,pairs);
}
