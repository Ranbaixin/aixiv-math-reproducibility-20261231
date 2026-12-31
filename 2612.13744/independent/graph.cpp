#include "orbit.hpp"
#include <string>
#include <bit>
using std::countr_zero;
using std::popcount;
constexpr int N=11,ALL=2047,CAP=65536, MAX5=55440;
constexpr int W=16;
struct alignas(64) Chunk{U bits[W];};
static Chunk inc[121];
static uint16_t misses[CAP];
static int chooseIndex[2048], heads[462*462], prev5[MAX5+1];
static U first5[MAX5+1], trans[CAP];
static uint16_t freeCols[11][2048], syms[11][11];
static int count5,num;
constexpr U xs=0x11111111111ULL;
inline bool disjoint(U x){return ((x-xs)&~x&(xs<<3))==0;}
template<int i> inline void enumerate(int cols,int symbols,U t){
    // Column and symbol sets still allowed within this half of the square.
    if constexpr(i==5 || i==11){
        if constexpr(i==11){cols^=ALL;symbols^=ALL;}
        int k=chooseIndex[cols]*462+chooseIndex[symbols];
        if constexpr(i==5){
            ++count5;assert(count5<=MAX5);
            prev5[count5]=heads[k];first5[count5]=t;heads[k]=count5;
        }else{
            for(int z=heads[k];z;z=prev5[z]){
                assert(num<CAP);trans[num++]=t|first5[z];
            }
        }
    }else{
        int j=i<5?i:i-1;
        for(unsigned ok=cols&freeCols[j][symbols];ok;ok&=ok-1){
            int col=countr_zero(ok);
            enumerate<i+1>(cols^(1<<col),symbols^syms[j][col],t|(U(col)<<(4*j)));
        }
    }
}
template<int row, int end> inline void tail(int cols,int symbols,U t){
    if constexpr(row==end){
        int k=chooseIndex[cols^ALL]*462+chooseIndex[symbols^ALL];
        for(int z=heads[k];z;z=prev5[z]){
            assert(num<CAP);trans[num++]=t|first5[z];
        }
    }else{
        for(unsigned ok=cols&freeCols[row][symbols];ok;ok&=ok-1){
            int col=countr_zero(ok);
            tail<row+1,end>(cols^(1<<col),symbols^syms[row][col],t|(U(col)<<(4*row)));
        }
    }
}
void prepare(Grid const& sq){
    memset(heads,0,sizeof heads);num=0;count5=0;
    for(int i=0;i<N;i++){
        uint16_t inv[N];
        for(int j=0;j<N;j++){
            syms[i][j]=1<<sq[i][j];
            inv[sq[i][j]]=1<<j;
        }
        for(unsigned k=1;k<=ALL;k++)
            freeCols[i][k]=freeCols[i][k&(k-1)]|inv[countr_zero(k)];
    }
    enumerate<0>(ALL,ALL,0);
    tail<5,11>(ALL,ALL,0);
    assert(num>0 && num<CAP);
}
template<int i> inline void fillone(U t,U bit,int j){
    inc[i*11+(t&15)].bits[j]|=bit;
    if constexpr(i<10)fillone<i+1>(t>>4,bit,j);
}
template<int i> inline U combine(U t,int j){
    U v=inc[i*11+(t&15)].bits[j];
    if constexpr(i<10)v|=combine<i+1>(t>>4,j);
    return v;
}
struct Row{
    int minimum=CAP,maximum=-1,nMin=0,nMax=0;
    U argmin=0,argmax=0;
    long twice=0;
    array<P,3> counts{};
};
void degrees(Row& row){
    std::fill_n(misses,num,0);
    for(int start=0;start<num;start+=64*W){
        memset(inc,0,sizeof inc);
        int through=std::min(num,start+64*W);
        for(int i=start;i<through;i++)fillone<0>(trans[i],U(1)<<(i&63),(i-start)>>6);
        for(int i=0;i<num;i++){
            U t=trans[i];int hit=0;
            #pragma GCC unroll 16
            for(int j=0;j<W;j++)hit+=popcount(combine<0>(t,j));
            misses[i]+=hit;
        }
    }
    for(int i=0;i<num;i++){
        int degree=num-misses[i];
        assert(degree>=0 && degree<num);
        row.twice+=degree;
        if(degree<row.minimum){row.minimum=degree;row.nMin=0;row.argmin=trans[i];}
        if(degree>row.maximum){row.maximum=degree;row.nMax=0;row.argmax=trans[i];}
        row.nMin+=degree==row.minimum;
        row.nMax+=degree==row.maximum;
    }
    assert((row.twice&1)==0);
}
void marked(Row& row){
    for(int f=0;f<3;f++){
        int base=2+3*f;
        int subset=3|(7<<base);
        U mask=0,pattern=0;
        for(int i=2;i<11;i++)if((subset>>i&1)==0){
            mask|=U(15)<<(4*i);pattern|=U(i)<<(4*i);
        }
        U chosen[3];int n=0;
        for(int i=0;i<num;i++)if((trans[i]&mask)==pattern){
            assert(n<3);chosen[n++]=trans[i];
        }
        assert(n==3);
        bool seen[3][121*121]={};
        for(int i=0;i<num;i++){
            U t=trans[i];
            bool a=disjoint(t^chosen[0]),b=disjoint(t^chosen[1]),c=disjoint(t^chosen[2]);
            if(!(a||b||c))continue;
            int code=0,amount=0;
            for(unsigned r=subset;r;r&=r-1){
                int j=countr_zero(r),col=(t>>(4*j))&15;
                if(subset&(1<<col)){code=code*121+j*11+col;amount++;}
            }
            assert(amount==2);
            if(a)seen[0][code]=true;
            if(b)seen[1][code]=true;
            if(c)seen[2][code]=true;
        }
        P &out=row.counts[f];
        for(int j=0;j<3;j++)out[j]=std::count(std::begin(seen[j]),std::end(seen[j]),true);
        std::sort(out.begin(),out.end());
    }
}
void init(){
    int c=0;
    for(unsigned i=0;i<=ALL;i++)if(popcount(i)==6)chooseIndex[i]=c++;
    assert(c==462);
}
void checksample(const Row& x){
    vector<U> order(trans,trans+num);
    std::sort(order.begin(),order.end());
    assert(std::adjacent_find(order.begin(),order.end())==order.end());
    for(int i=0;i<num;i++){
        int hits=0;
        for(int j=0;j<num;j++){
            U d=trans[i]^trans[j];
            bool ok=true;
            for(int k=0;k<11;k++)if(((d>>(4*k))&15)==0){ok=false;break;}
            assert(ok==disjoint(d));hits+=!ok;
        }
        assert(hits==misses[i]);
    }
    printf("sample n=%d min=%d max=%d twice=%ld\n",num,x.minimum,x.maximum,x.twice);fflush(stdout);
}
int main(int argc,char**argv){
    assert(argc==4);
    auto reps=makeorbits();init();
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
    bool sample=lo==hi;
    assert(lo>=0 && lo<=hi && hi<=int(reps.size()));
    if(sample){assert(lo<int(reps.size()));hi++;}
    FILE *fp=fopen(argv[3],"wx");assert(fp);
    double t0=double(clock())/CLOCKS_PER_SEC;
    for(int i=lo;i<hi;i++){
        auto k=reps.at(i);
        auto grid=Param(k.sign,k.c).square();
        prepare(grid);
        Row r;
        degrees(r);marked(r);
        if(sample)checksample(r);
        fprintf(fp,"%d\t%d\t%d\t%d\t%d\t%d\t%ld\t%lu\t%lu",i,num,r.minimum,r.nMin,r.maximum,r.nMax,r.twice,r.argmin,r.argmax);
        for(P v:r.counts)for(int z:v)fprintf(fp,"\t%d",z);
        fputc('\n',fp);
        if(i==lo||i==lo+99||(i+1)%500==0||i+1==hi){
            assert(fflush(fp)==0);
            printf("through %d rows %d cpu %.3f\n",i,i-lo+1,double(clock())/CLOCKS_PER_SEC-t0);fflush(stdout);
        }
    }
    assert(fclose(fp)==0);
}
