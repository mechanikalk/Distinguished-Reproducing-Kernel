#define main relation_main
#include "relation_search.c"
#undef main
// Find a rational function R(k)=B(k)/A(k) of degree <=d that
// interpolates (k,x_k) for k=1..N, using the extended Euclidean
// algorithm on the vanishing polynomial M(k)=prod(k-i) and the
// interpolating polynomial P(k).
// We want x A(k)+B(k)=0 at the points, i.e., P(k) A(k)+B(k) ≡0 mod M.
// The extended Euclidean algorithm on M and P gives remainders r_i =
// s_i M + t_i P. When deg r_i <= d, we have r_i = t_i P mod M, so
// B=r_i and A=t_i give B = t_i P mod M, i.e., P A - B = 0 with a sign.
// Use the relation x A + B=0, so B=-r_i and A=t_i.
int main(int argc,char**argv){
    int d=argc>1?atoi(argv[1]):1000;
    int N=2*d+10;
    Pminus2=P; Pminus2.v[0]-=2;
    // Compute x_k for k=1..N.
    fe *xs=malloc(sizeof(fe)*(N+1));
    for(int k=1;k<=N;k++){fe x,y;point_mul(k,&x,&y);xs[k]=x;}
    // Build M(k)=prod_{i=1}^N (k-i) mod p.
    // Polynomial arithmetic in normal form, then convert to Montgomery
    // for speed? Use Montgomery throughout.
    // M coefficients in Montgomery form.
    fe *M=calloc(N+1,sizeof(fe));
    M[0]=MONT_R; // 1
    int degM=0;
    for(int i=1;i<=N;i++){
        // M *= (k-i)
        fe ki=to_mont(fe_from_u64(i));
        for(int j=degM+1;j>=0;j--){
            fe term = j? M[j-1] : fe_from_u64(0);
            M[j]=fe_sub(term,mont_mul(M[j],ki));
        }
        degM++;
    }
    // Interpolate P(k) with P(i)=x_i using Lagrange interpolation.
    // P(k)=sum x_i * L_i(k), L_i(k)=M(k)/((k-i) M'(i)).
    // Compute M'(i) and the coefficients via synthetic division.
    fe *Ppoly=calloc(N,sizeof(fe));
    for(int i=1;i<=N;i++){
        // Synthetic division of M by (k-i): coefficients q.
        fe *q=calloc(N,sizeof(fe));
        fe rem=fe_from_u64(0);
        fe ki=to_mont(fe_from_u64(i));
        for(int j=N;j>=1;j--){
            // q[j-1] = M[j] + ki*q[j] (synthetic division)
            // We need to process from the highest coefficient down.
        }
        // Use the standard synthetic division: bring down M[N], then
        // q[j] = M[j+1] + i*q[j+1].
        q[N-1]=M[N];
        for(int j=N-2;j>=0;j--) q[j]=fe_add(M[j+1],mont_mul(ki,q[j+1]));
        rem=fe_add(M[0],mont_mul(ki,q[0]));
        // rem should be 0.
        // M'(i)=product_{j!=i}(i-j)
        fe deriv=MONT_R;
        for(int j=1;j<=N;j++)if(j!=i){
            fe diff=fe_sub(to_mont(fe_from_u64(i)),to_mont(fe_from_u64(j)));
            deriv=mont_mul(deriv,diff);
        }
        fe coeff=mont_mul(to_mont(xs[i]),mont_pow_fe(deriv,Pminus2));
        for(int j=0;j<N;j++) Ppoly[j]=fe_add(Ppoly[j],mont_mul(coeff,q[j]));
        free(q);
    }
    // Extended Euclidean algorithm on M and Ppoly.
    // r0=M, r1=Ppoly; t0=0,t1=1.
    fe *r0=M,*r1=Ppoly;
    int deg0=N,deg1=N-1;
    fe *t0=calloc(2*N+1,sizeof(fe));
    fe *t1=calloc(2*N+1,sizeof(fe)); t1[0]=MONT_R;
    int deg_t0=0, deg_t1=0;
    while(deg1>d){
        // divide r0 by r1
        int dq=deg0-deg1;
        fe *q=calloc(dq+1,sizeof(fe));
        fe *r=malloc((deg0+1)*sizeof(fe));
        for(int i=0;i<=deg0;i++)r[i]=r0[i];
        fe invlead=mont_pow_fe(r1[deg1],Pminus2);
        for(int i=deg0;i>=deg1;i--){
            fe coef=mont_mul(r[i],invlead);
            q[i-deg1]=coef;
            for(int j=0;j<=deg1;j++) r[i-deg1+j]=fe_sub(r[i-deg1+j],mont_mul(coef,r1[j]));
        }
        int newdeg=deg1-1;
        while(newdeg>=0 && fe_iszero(r[newdeg]))newdeg--;
        // t_new = t0 - q*t1
        fe *tnew=calloc(2*N+1,sizeof(fe));
        for(int i=0;i<=dq;i++)for(int j=0;j<=deg_t1;j++) tnew[i+j]=fe_sub(tnew[i+j],mont_mul(q[i],t1[j]));
        for(int i=0;i<=2*N;i++)tnew[i]=fe_add(tnew[i],t0[i]);
        int deg_tnew=deg_t0;
        if(dq+deg_t1>deg_tnew)deg_tnew=dq+deg_t1;
        while(deg_tnew>0 && fe_iszero(tnew[deg_tnew]))deg_tnew--;
        // shift
        free(r0);r0=r1;deg0=deg1;
        r1=r;deg1=newdeg;
        free(t0);t0=t1;t1=tnew;
        deg_t0=deg_t1;deg_t1=deg_tnew;
        free(q);
    }
    // r1 = t1*Ppoly mod M, so x*t1 - r1 = 0 at the points? We have
    // r1 = t1*Ppoly + s*M, so Ppoly = r1/t1 mod M. Then x = Ppoly(k)
    // at the points, so x*t1 - r1=0. Thus A=t1, B=-r1.
    printf("Pade d=%d degA=%d degB=%d\n",d,deg1,deg1);
    for(int i=0;i<=2*N;i++)if(!fe_iszero(t1[i])){printf("A %d ",i);fe_print(from_mont(t1[i]));printf("\n");}
    for(int i=0;i<=deg1;i++)if(!fe_iszero(r1[i])){printf("B %d ",i);fe_print(from_mont(fe_sub(fe_from_u64(0),r1[i])));printf("\n");}
    return 0;
}
