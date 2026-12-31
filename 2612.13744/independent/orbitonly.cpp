#include "orbit.hpp"
int main(){
    auto reps=makeorbits();
    FILE *f=fopen("independent-orbits.tsv","wx");assert(f);
    for(int i=0;i<int(reps.size());i++){
        auto x=reps[i];fprintf(f,"%d\t%d",i,x.sign>>12);
        for(int b:vec6(x.sign&4095,4))fprintf(f,"\t%d",b);
        for(int c:vec6(x.c,3))fprintf(f,"\t%d",c);
        fprintf(f,"\t%d\t%d\t%d\n",x.w,x.r,x.iso);
        if(i==58012||i==27383){
            printf("%d\n",i);
            for(auto row:Param(x.sign,x.c).square()){
                for(int n:row)printf("%X",n);
                puts("");
            }
        }
    }
    assert(fclose(f)==0);
}
