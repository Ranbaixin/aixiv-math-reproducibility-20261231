#pragma once
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
#include <ctime>
using std::array;
using std::vector;
using P = array<int,3>;
using S = array<int,6>;
using E = array<P,3>;
using L = array<P,6>;
using Map = array<int,11>;
using Grid = array<Map,11>;
using U = uint64_t;
static constexpr P perms[]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
int sgn(P p){return (p[1]-p[0]+3)%3==1 ? 1:-1;}
int mod3(int x){return (x%3+3)%3;}
int bitSign(int x,int bit){return ((x>>bit)&1) ? -1:1;}
P tern(int x){return P{x/9,x/3%3,x%3};}
S vec6(int n,int base){S v{}; for(int j=5;j>=0;--j){v[j]=n%base;n/=base;}return v;}
int dot(P x,P y){return x[0]*y[0]+x[1]*y[1]+x[2]*y[2];}
S blockindex(P p,P q){
    S out{};
    for(int i=0;i<6;i++){
        P r{};
        for(int j=0;j<3;j++)r[p[j]]=q[perms[i][j]];
        int k=0;while(k<6 && r!=perms[k])k++;
        assert(k<6);out[i]=k;
    }
    return out;
}
struct Param{
    E e{};L l{};S c{};
    Param(int signs,int constants){
        int h=signs>>12;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)
            e[i][j]=(i*j==0)?1:bitSign(h,6-2*i-j);
        S slopes=vec6(signs&4095,4);
        for(int i=0;i<6;i++)l[i]={1,bitSign(slopes[i],1),bitSign(slopes[i],0)};
        c=vec6(constants,3);
    }
    Grid square()const{
        Grid m;for(auto& row:m)row.fill(-1);
        auto put=[&](P cell){int& x=m.at(cell[0]).at(cell[1]);assert(x==-1 && unsigned(cell[2])<11);x=cell[2];};
        for(int a=0;a<2;a++)for(int b=0;b<2;b++)put({a,b,1^a^b});
        for(int f=0;f<3;f++)for(int j=0;j<3;j++){
            int y=2+3*f+j;
            put({y,y,y});
            for(int i=0;i<3;i++)for(int t:{1,-1}){
                P cell{};
                cell[i]=t<0;cell[(i+1)%3]=y;
                cell[(i+2)%3]=2+3*f+mod3(j+t*e[i][f]);
                put(cell);
            }
        }
        for(int k=0;k<6;k++)for(int b=0;b<3;b++)for(int h=0;h<3;h++){
            P z={2+mod3(c[k]-l[k][1]*b-l[k][2]*h),5+b,8+h};
            P v{};for(int i=0;i<3;i++)v[i]=z[perms[k][i]];
            put(v);
        }
        for(int i=0;i<11;i++){
            int x=0,y=0;
            for(int j=0;j<11;j++){
                assert(unsigned(m[i][j])<11 && unsigned(m[j][i])<11);
                x|=1<<m[i][j];y|=1<<m[j][i];
            }
            assert(x==2047 && y==2047);
        }
        return m;
    }
};
struct Action {
    int newSign; S pi,g; L newL;
    Action(const Param& x,P p,P q){
        int s=sgn(p),a0=s;for(int i:p)a0*=x.e[i][q[0]];
        P a{},d{};
        for(int i=0;i<3;i++)d[i]=s*a0*x.e[p[i]][q[0]];
        assert(d[0]*d[1]*d[2]==1);
        for(int j=0;j<3;j++)a[j]=s*d[0]*x.e[p[0]][q[j]];
        newSign=0;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            int sign=s*d[i]*a[j]*x.e[p[i]][q[j]];
            if(i*j==0){assert(sign==1);}else newSign=2*newSign+(sign<0);
        }
        pi=blockindex(p,q);
        for(int k=0;k<6;k++){
            g[k]=a0*x.l[pi[k]][q[0]];
            for(int j=0;j<3;j++){
                newL[k][j]=g[k]*a[j]*x.l[pi[k]][q[j]];
                if(j==0){assert(newL[k][j]==1);}else newSign=2*newSign+(newL[k][j]<0);
            }
        }
    }
    int act(S c,P b)const{
        int v=0;
        for(int k=0;k<6;k++)v=3*v+mod3(g[k]*c[pi[k]]+dot(newL[k],b));
        return newSign*729+v;
    }
};
struct Representative{int sign,c,w,r,iso;};
vector<Representative> makeorbits(){
    // Directly enumerate all 36 x 27 actions on each lexicographic leader.
    vector<uint16_t> owner(65536*729);
    vector<Representative> reps;
    long sum=0,iso=0;
    for(int key=0;key<(int)owner.size();key++){
        if(owner[key])continue;
        int id=int(reps.size())+1;assert(id<65536);
        int w=0,r=0,t=0;
        Param x(key/729,key%729);
        for(P p:perms){
            bool fixes=false;
            for(P q:perms){
                Action transform(x,p,q);
                for(int j=0;j<27;j++){
                    int y=transform.act(x.c,tern(j));
                    assert(y>=key && y<int(owner.size()));
                    if(y==key){r++;fixes=true;}
                    if(!owner[y]){owner[y]=id;w++;}
                    else assert(owner[y]==id);
                }
            }
            t+=fixes;
        }
        assert(t>0 && 6%t==0 && r*w==972);
        reps.push_back({key/729,key%729,w,r,6/t});
        sum+=w;iso+=6/t;
    }
    assert(sum==long(owner.size()) && std::find(owner.begin(),owner.end(),0)==owner.end());
    printf("classes %zu iso %ld normalized %ld cpu %.3f\n",reps.size(),iso,sum,double(clock())/CLOCKS_PER_SEC);
    fflush(stdout);
    return reps;
}
