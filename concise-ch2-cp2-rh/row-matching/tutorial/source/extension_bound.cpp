// Can a symmetric extension of E,O,F,J keeping O blank recover every old
// entry at all four old starts? Rows are bitsets with E at bit 0, O at 1,
// F at 2 and J at 3. Only the first return is needed for the lower bound.
// Build with c++ -std=c++17 -O3 extension_bound.cpp -o extension_bound
#include <cassert>
#include <iostream>
#include <string>
using namespace std;
struct Solver {
    static constexpr int N=12;
    int n, rows[N]{0b1001,0,0b1100,0b0101}, axis[N], parent[N*N];
    long long count=0,good=0;
    int root(int a) {
        while (parent[a]!=a){parent[a]=parent[parent[a]]; a=parent[a];}
        return a;
    }
    // Components of the simultaneous projection graph are ActiveLink.
    // For each eligible axis, combine all silent readers before enumerating
    // active readers. No assumption of distinct rows or unique blanks.
    bool valid(){
        int all=(1<<n)-1, units=0,live=0;
        for(int i=0;i<n;i++){
            int q=rows[i],v=0;
            for(int j=0;j<n;j++) if(q==rows[j] || !(q&rows[j]))v|=1<<j;
            axis[i]=v;
            if(q) live|=1<<i;
            if(q>>i&1) units|=1<<i;
        }
        for(int i=0;i<n*n;i++)parent[i]=i;
        for(int us=units;us;us&=us-1) {
            int e=__builtin_ctz(us),D=axis[e],ks=0;
            for(int a=D;a;a&=a-1)ks|=rows[__builtin_ctz(a)];
            int fs=live&~ks;
            if(!fs) continue;
            // Agreement under at least one silent live reader.
            int agree[N]={};
            for(int f=fs;f;f&=f-1){
                int H=axis[__builtin_ctz(f)];
                for(int i=0;i<n;i++){
                    int v=0;
                    for(int j=0;j<n;j++) if(!((rows[i]^rows[j])&H))v|=1<<j;
                    agree[i]|=v;
                }
            }
            for(int k=ks;k;k&=k-1){
                int H=axis[__builtin_ctz(k)],opt[N]={},enabled=0;
                for(int i=0;i<n;i++){
                    int v=0;
                    for(int h=D;h;h&=h-1){
                        int a=__builtin_ctz(h);
                        if(!((rows[i]^rows[a])&H))v|=1<<a;
                    }
                    opt[i]=v;
                    if(v)enabled|=1<<i;
                }
                for(int rs=enabled;rs;rs&=rs-1){
                    int r=__builtin_ctz(rs);
                    for(int ss=enabled&agree[r];ss;ss&=ss-1){
                        int s=__builtin_ctz(ss),p=root(r*n+s);
                        for(int aa=opt[r];aa;aa&=aa-1){
                            int a=__builtin_ctz(aa);
                            for(int bb=opt[s];bb;bb&=bb-1){
                                int b=__builtin_ctz(bb),v=root(a*n+b);
                                if(p!=v)parent[v]=p;
                            }
                        }
                    }
                }
            }
            if(root(0)==root(1))return false; // (E,E) and (E,O) cannot be linked.
        }
        // Since O is blank, each (x,O) already hits a blank second slot.
        // For the other old k there is an old yes to recover, so (x,k)
        // must also reach some (d,o) with blank o. This suffices for the
        // positive cases via z=k. Reject a connected (x,z) if row z adds
        // any yes in the old columns that k lacks (symmetry gives Q(t,z)).
        bool blank[N*N]={};
        for(int i=0;i<n;i++)for(int b=all^live;b;b&=b-1)blank[root(i*n+__builtin_ctz(b))]=true;
        for(int x=0;x<4;x++)for(int j=0;j<4;j++){
            int v=root(x*n+j);
            if(!blank[v])return false;
            for(int z=0;z<n;z++)if((rows[z]&~rows[j]&15) && root(x*n+z)==v)return false;
        }
        return true;
    }
    void edges(int i,int j){
        if(i==n){
            count++;
            if(valid()){
                if(++good<=10){
                    for(int l=0;l<n;l++){for(int r=0;r<n;r++)cout<<((rows[l]>>r)&1);cout<<'/';}
                    cout<<endl;
                }
            }
            return;
        }
        if(j==n){edges(i+1,i+2);return;}
        edges(i,j+1);
        rows[i]^=1<<j;rows[j]^=1<<i;
        edges(i,j+1);
        rows[i]^=1<<j;rows[j]^=1<<i;
    }
    // Sort new names by their bits at E,F,J and their own diagonal.
    // All upper-triangular choices among the new names are still tested.
    // Ties can cause repeated cases. No equivalence class is omitted.
    void add(int i,int start){
        if(i==n){edges(4,5);return;}
        for(int a=start;a<16;a++){
            int bits=(a&1)|((a&6)<<1);
            rows[i]=bits|((a>>3)<<i);
            for(int k=0;k<4;k++)rows[k]^=((bits>>k)&1)<<i;
            add(i+1,a);
            for(int k=0;k<4;k++)rows[k]^=((bits>>k)&1)<<i;
        }
    }
};
int main(int argc,char**argv){
    int bound = argc>1 ? stoi(argv[1]) : 9;
    if(bound<4 || bound>9) return 2;
    constexpr long long expected[] = {1,16,272,6528,248064,15876096};
    for(int n=4;n<=bound;n++){
        Solver s;
        s.n=n;
        s.add(4,0);
        cout<<"names "<<n<<" checked "<<s.count<<" pass "<<s.good<<endl;
        assert(s.count==expected[n-4] && s.good==0);
    }
}
