// Finite enumerator, GNU C++17. Input: one canonical parameter tuple per line.
// No file operations. One thread. Always compile with assertions enabled.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <cstdio>
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <vector>
using std::uint64_t;
using std::vector;
constexpr int full=2047, R=462;
constexpr int perm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
int n5[2048], indexAt[R*R], prevAt[55441], symbols[11][11], availableBits[11][11];
unsigned wordAt[55441];
int mark[11][11], cells[3][11][11], count5;
vector<uint64_t> solutions;
int column(uint64_t a,int j){return (a>>(4*j))&15;}
int layer(int j,int x){return 2+j*3+(x+12)%3;}
int parity(int bit){return bit?-1:1;}

void put(int i,int a,int b,int c){
    int v[3];
    v[i]=a;v[(i+1)%3]=b;v[(i+2)%3]=c;
    int &s=symbols[v[0]][v[1]];
    assert(s==-1);s=v[2];
}
void latin(int h,const int *l,const int *v){
    for(auto& row:symbols)std::fill(row,row+11,-1);
    for(int a=0;a<2;++a)for(int b=0;b<2;++b)put(0,a,b,1^a^b);
    for(int x=2;x<11;++x)put(0,x,x,x);
    for(int i=0;i<3;++i)for(int j=0;j<3;++j){
        int bit=(i*j==0)?0:((h>>(6-2*i-j))&1);
        for(int t=0;t<2;++t)for(int x=0;x<3;++x){
            put(i,t,layer(j,x),layer(j,x+parity(bit)*parity(t)));
        }
    }
    for(int i=0;i<6;++i){
        int p=parity(l[i]&2),q=parity(l[i]&1);
        for(int a=0;a<3;++a)for(int b=0;b<3;++b){
            int tags[]={layer(0,a),layer(1,b),layer(2,q*(v[i]-a-p*b))};
            put(0,tags[perm[i][0]],tags[perm[i][1]],tags[perm[i][2]]);
        }
    }
    for(int i=0;i<11;++i){
        int a=0,b=0;
        for(int j=0;j<11;++j){
            int s=symbols[i][j], r=symbols[j][i];
            assert(s>=0 && s<11 && r>=0 && r<11);
            a|=1<<s; b|=1<<r;
            availableBits[i][j]=1<<s;
            mark[i][j]=(i>=2 && i==j)?(1<<(2*((i-2)/3))):0;
            for(int f=0;f<3;++f){
                bool inside=(i<2||(i-2)/3==f)&&(j<2||(j-2)/3==f);
                int row=i<2?i:2+(i-2)%3, col=j<2?j:2+(j-2)%3;
                cells[f][i][j]=inside?(1<<(row*5+col)):0;
            }
        }
        assert(a==full && b==full);
    }
}

template<int I> void left(int c,int s,unsigned seq){
    if constexpr (I==5){
        int key=n5[c]*R+n5[s];
        int h=++count5;
        assert(h<=55440);
        wordAt[h]=seq;
        prevAt[h]=indexAt[key];
        indexAt[key]=h;
    }else{
        for(unsigned a=c;a;a&=a-1){
            int j=__builtin_ctz(a);
            int z=availableBits[I][j];
            if(z&s)left<I+1>(c^(1<<j),s^z,seq|unsigned(j)<<(4*I));
        }
    }
}
template<int I> void right(int c,int s,uint64_t seq){
    if constexpr (I==11){
        int key=n5[full^c]*R+n5[full^s];
        for(int h=indexAt[key];h;h=prevAt[h]){
            assert(solutions.size()<65536);
            solutions.push_back(seq|wordAt[h]);
        }
    }else{
        for(unsigned a=c;a;a&=a-1){
            int j=__builtin_ctz(a),z=availableBits[I][j];
            if(z&s)right<I+1>(c^(1<<j),s^z,seq|uint64_t(j)<<(4*I));
        }
    }
}
int main(){
    int b=0;
    for(int c=0;c<=full;++c){
        if(__builtin_popcount((unsigned)c)==6)n5[c]=b++;
    }
    assert(b==R);
    int id,h,w,aut,iso,l[6],v[6],last=-1;
    while(std::scanf("%d",&id)==1){
        assert(id>=0 && id>last);
        last=id;
        assert(std::scanf("%d",&h)==1 && h>=0 && h<=15);
        for(int &x:l)assert(std::scanf("%d",&x)==1 && x>=0 && x<4);
        for(int &x:v)assert(std::scanf("%d",&x)==1 && x>=0 && x<3);
        assert(std::scanf("%d%d%d",&w,&aut,&iso)==3);
        assert(w>=1 && w<=972 && aut>=1 && aut<=972 && w*aut==972 && iso>0 && 6%iso==0);
        latin(h,l,v);
        count5=0;
        std::fill(indexAt,indexAt+R*R,0);
        solutions.clear();
        left<0>(full,full,0);right<5>(full,full,0);
        int n=int(solutions.size());
        assert(n>0);
        int width=(n+63)/64;
        vector<uint64_t> inc(121*width);
        int spot[3][3]={},found[3]={};
        for(int k=0;k<n;k++){
            uint64_t x=solutions[k];int y=0;
            for(int r=0;r<11;r++){
                int col=column(x,r);
                y+=mark[r][col];
                inc[(11*r+col)*width+(k>>6)]|=uint64_t(1)<<(k&63);
            }
            for(int f=0;f<3;f++)if(y==63-(2<<(2*f))){
                assert(found[f]<3);
                spot[f][found[f]++]=k;
            }
        }
        for(int k:found)assert(k==3);
        const uint64_t* ptr[11];
        int low=n,high=-1,lc=0,hc=0;uint64_t a=0,z=0;
        unsigned long long total=0;
        int score[3][3]={};
        for(int k=0;k<n;k++){
            uint64_t x=solutions[k];
            for(int r=0;r<11;r++)ptr[r]=&inc[(r*11+column(x,r))*width];
            int f=-1,g=-1;
            for(int j=0;j<3;j++)for(int q=0;q<3;q++)
                if(k==spot[j][q]){f=j;g=q;}
            int meet=0;bool pairs[25][25]={};
            int valid=0;
            for(int j=0;j<width;j++){
                uint64_t hit=ptr[0][j]|ptr[1][j]|ptr[2][j]|ptr[3][j]|ptr[4][j]|
                             ptr[5][j]|ptr[6][j]|ptr[7][j]|ptr[8][j]|ptr[9][j]|ptr[10][j];
                meet+=__builtin_popcountll(hit);
                if(f>=0){
                    uint64_t dis=~hit;
                    if(j==width-1 && (n&63))dis&=(uint64_t(1)<<(n&63))-1;
                    for(;dis;dis&=dis-1){
                        uint64_t u=solutions[64*j+__builtin_ctzll(dis)];
                        unsigned mask=cells[f][0][column(u,0)]|cells[f][1][column(u,1)];
                        for(int r=2+3*f;r<5+3*f;r++)mask|=cells[f][r][column(u,r)];
                        assert(__builtin_popcount(mask)==2);
                        int i=__builtin_ctz(mask),l2=31-__builtin_clz(mask);
                        if(!pairs[i][l2]){
                            pairs[i][l2]=true;
                            ++valid;
                        }
                    }
                }
            }
            if(f>=0)score[f][g]=valid;
            int degree=n-meet;
            total+=degree;
            if(degree<low){a=x;low=degree;lc=0;}
            if(degree>high){z=x;high=degree;hc=0;}
            lc+=degree==low;hc+=degree==high;
        }
        assert(total%2==0 && low>=0 && high<n);
        std::printf("%d %d %d %d %d %d %llu %llu %llu",id,n,low,lc,high,hc,total,
                    (unsigned long long)a,(unsigned long long)z);
        for(auto &row:score){
            std::sort(row,row+3);
            for(int j:row)std::printf(" %d",j);
        }
        std::putchar('\n');
    }
    assert(last>=0 && std::feof(stdin));
    return 0;
}
