// A separate direct count on all 31104 elements. No orbit table or other inputs.
// For a fixed element count the block parameters by walking the cycles,
// trying each of 12 possible (slope,constant) as its starting value.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <array>
#include <cassert>
#include <cstdio>
#include <algorithm>
using P=std::array<int,3>;
int sign(int v,int j){return v>>j&1?-1:1;}
int main(){
    std::array<P,6> permutations{};
    P x{0,1,2};
    int size=0;
    do{permutations[size++]=x;}while(std::next_permutation(x.begin(),x.end()));
    assert(size==6);
    long all=0,axisFixed=0;int tested=0;
    for(P p:permutations){
        for(P q:permutations){
            int parity=1;
            for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)if(p[i]>p[j])parity=-parity;
            int map[6]{};
            for(int k=0;k<6;k++){
                P to{};
                for(int i=0;i<3;i++)to[p[i]]=q[permutations[k][i]];
                int dest=std::find(permutations.begin(),permutations.end(),to)-permutations.begin();
                assert(dest<6);map[dest]=k;
            }
            long result=0;
            for(int core=0;core<8;core++){
                if(sign(core,0)*sign(core,1)*sign(core,2)<0)continue;
                for(int slope=0;slope<8;slope++){
                    int signcount=0;
                    for(int h=0;h<512;h++){
                        bool valid=true;
                        for(int j=0;j<3;j++)for(int i=0;i<3;i++)
                            valid&=sign(h,i*3+j)==parity*sign(core,i)*sign(slope,j)*sign(h,3*p[i]+q[j]);
                        signcount+=valid;
                    }
                    for(int b=0;b<27;b++){
                        tested++;
                        if(!signcount)continue;
                        P translation={b%3,(b/3)%3,b/9};
                        bool done[6]{};
                        int ways=1;
                        for(int start=0;start<6;start++){
                            if(done[start])continue;
                            int count=0;
                            for(int seed=0;seed<12;seed++){
                                int loc=start;
                                P l={1,sign(seed/3,0),sign(seed/3,1)}, orig=l;
                                int c=seed%3;
                                do{
                                    P changed;
                                    for(int j=0;j<3;j++)changed[j]=l[q[j]]*sign(slope,j);
                                    int g=changed[0];
                                    c*=g;
                                    for(int j=0;j<3;j++){
                                        l[j]=changed[j]*g;
                                        c+=l[j]*translation[j];
                                    }
                                    c=(c%3+3)%3;
                                    done[loc]=true;
                                    loc=map[loc];
                                }while(loc!=start);
                                count+=c==seed%3 && l==orig;
                            }
                            ways*=count;
                        }
                        result+=long(ways)*signcount;
                    }
                }
            }
            printf("%d%d%d %d%d%d %ld\n",p[0],p[1],p[2],q[0],q[1],q[2],result);
            all+=result;
            if(p==permutations.front())axisFixed+=result;
        }
    }
    assert(tested==31104 && all%tested==0 && axisFixed%5184==0);
    printf("total %ld %ld %d\n",all/tested,axisFixed/5184,tested);
}
