#define main relation_main
#include "relation_search.c"
#undef main
int main(){
    int d=2,N=2*d+4;
    Pminus2=P;Pminus2.v[0]-=2;
    fe *xs=malloc(sizeof(fe)*(N+1));
    for(int k=1;k<=N;k++){fe x,y;point_mul(k,&x,&y);xs[k]=x;}
    // Build M(k)=prod_{i=1}^N (k-i) in Montgomery form.
    fe *M=calloc(N+1,sizeof(fe));M[0]=MONT_R;
    int degM=0;
    for(int i=1;i<=N;i++){
        fe ki=to_mont(fe_from_u64(i));
        for(int j=degM+1;j>=0;j--){fe term=j?M[j-1]:fe_from_u64(0);M[j]=fe_sub(term,mont_mul(M[j],ki));}
        degM++;
    }
    // Verify M(i)=0.
    for(int i=1;i<=N;i++){
        fe ki=to_mont(fe_from_u64(i));
        fe val=fe_from_u64(0);
        for(int j=N;j>=0;j--)val=fe_add(mont_mul(val,ki),M[j]);
        printf("M(%d)=",i);fe_print(from_mont(val));printf("\n");
    }
    // Interpolate P(k) using Lagrange and verify P(i)=x_i.
    fe *Ppoly=calloc(N,sizeof(fe));
    for(int i=1;i<=N;i++){
        fe *q=calloc(N,sizeof(fe));
        q[N-1]=M[N];
        fe ki=to_mont(fe_from_u64(i));
        for(int j=N-2;j>=0;j--)q[j]=fe_add(M[j+1],mont_mul(ki,q[j+1]));
        fe deriv=MONT_R;
        for(int j=1;j<=N;j++)if(j!=i)deriv=mont_mul(deriv,fe_sub(to_mont(fe_from_u64(i)),to_mont(fe_from_u64(j))));
        fe coeff=mont_mul(to_mont(xs[i]),mont_pow_fe(deriv,Pminus2));
        for(int j=0;j<N;j++)Ppoly[j]=fe_add(Ppoly[j],mont_mul(coeff,q[j]));
        free(q);
    }
    for(int i=1;i<=N;i++){
        fe ki=to_mont(fe_from_u64(i));fe val=fe_from_u64(0);
        for(int j=N-1;j>=0;j--)val=fe_add(mont_mul(val,ki),Ppoly[j]);
        printf("P(%d)=",i);fe_print(from_mont(val));printf(" x=");fe_print(xs[i]);printf("\n");
    }
    return 0;
}
