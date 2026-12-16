#define main relation_main
#include "relation_search.c"
#undef main
int main(){
    int N=4;
    Pminus2=P;Pminus2.v[0]-=2;
    fe *xs=malloc(sizeof(fe)*(N+1));
    for(int k=1;k<=N;k++){fe x,y;point_mul(k,&x,&y);xs[k]=x;}
    fe *M=calloc(N+1,sizeof(fe));M[0]=MONT_R;int degM=0;
    for(int i=1;i<=N;i++){fe ki=to_mont(fe_from_u64(i));for(int j=degM+1;j>=0;j--){fe term=j?M[j-1]:fe_from_u64(0);M[j]=fe_sub(term,mont_mul(M[j],ki));}degM++;}
    // Print M coefficients.
    for(int j=0;j<=N;j++){printf("M[%d]=",j);fe_print(from_mont(M[j]));printf("\n");}
    // For i=1, compute Q and derivative.
    int i=1;fe ki=to_mont(fe_from_u64(i));
    fe *q=calloc(N,sizeof(fe));q[N-1]=M[N];
    for(int j=N-2;j>=0;j--)q[j]=fe_add(M[j+1],mont_mul(ki,q[j+1]));
    for(int j=0;j<N;j++){printf("Q[%d]=",j);fe_print(from_mont(q[j]));printf("\n");}
    fe deriv=MONT_R;
    for(int j=1;j<=N;j++)if(j!=i)deriv=mont_mul(deriv,fe_sub(to_mont(fe_from_u64(i)),to_mont(fe_from_u64(j))));
    printf("deriv=");fe_print(from_mont(deriv));printf("\n");
    // Evaluate Q(1)
    fe val=fe_from_u64(0);
    for(int j=N-1;j>=0;j--)val=fe_add(mont_mul(val,ki),q[j]);
    printf("Q(1)=");fe_print(from_mont(val));printf("\n");
    return 0;
}
