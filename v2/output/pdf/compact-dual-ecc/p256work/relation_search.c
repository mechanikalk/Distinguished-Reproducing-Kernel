#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
// P-256 field arithmetic using 4x64-bit limbs.
typedef unsigned __int128 u128;
typedef struct { uint64_t v[4]; } fe;
static const fe P = {{0xFFFFFFFFFFFFFFFFULL,0x00000000FFFFFFFFULL,0x0000000000000000ULL,0xFFFFFFFF00000001ULL}};
static const fe B = {{0x7D2604B90E2B3E4BULL,0x3BCE3C3E27D2604BULL,0x651D06B0CC53B0F6ULL,0x5AC635D8AA3A93E7ULL}};
// Note: B limbs above are wrong; use the correct value below.
static const fe Bc = {{0xB3EBBD55769886BCULL,0x651D06B0CC53B0F6ULL,0x3BCE3C3E27D2604BULL,0x5AC635D8AA3A93E7ULL}};
static const fe Gx = {{0xF4A13945D898C296ULL,0x77037D812DEB33A0ULL,0xF8BCE6E563A440F2ULL,0x6B17D1F2E12C4247ULL}};
static const fe Gy = {{0xCBB6406837BF51F5ULL,0x6B315ECECBB64068ULL,0x8EE7EB4A7C0F9E16ULL,0x4FE342E2FE1A7F9BULL}};
static fe fe_add(fe a, fe b) {
    fe r; u128 carry=0;
    for(int i=0;i<4;i++){ u128 cur=(u128)a.v[i]+b.v[i]+carry; r.v[i]=(uint64_t)cur; carry=cur>>64; }
    // If carry or r>=p, subtract p. Since a,b<p, r<2p+1, one
    // subtraction suffices. Compute r-p and select.
    fe s; u128 borrow=0;
    for(int i=0;i<4;i++){ u128 cur=(u128)r.v[i]-P.v[i]-borrow; s.v[i]=(uint64_t)cur; borrow=(cur>>64)&1; }
    if(carry || !borrow) return s;
    return r;
}
static fe fe_sub(fe a, fe b) {
    fe r; u128 borrow=0;
    for(int i=0;i<4;i++){ u128 cur=(u128)a.v[i]-b.v[i]-borrow; r.v[i]=(uint64_t)cur; borrow=(cur>>64)&1; }
    if(borrow){ // add p
        u128 carry=0;
        for(int i=0;i<4;i++){ u128 cur=(u128)r.v[i]+P.v[i]+carry; r.v[i]=(uint64_t)cur; carry=cur>>64; }
    }
    return r;
}
static fe fe_mul(fe a, fe b) {
    uint64_t t[8]={0};
    for(int i=0;i<4;i++){
        u128 carry=0;
        for(int j=0;j<4;j++){
            u128 cur=(u128)a.v[i]*b.v[j]+t[i+j]+carry;
            t[i+j]=(uint64_t)cur; carry=cur>>64;
        }
        int k=i+4;
        while(carry){ u128 cur=(u128)t[k]+carry; t[k]=(uint64_t)cur; carry=cur>>64; k++; }
    }
    // Reduce using p = 2^256 - c, c = 2^224 - 2^192 - 2^96 + 1.
    for(int iter=0;iter<8;iter++){
        uint64_t h[4]={t[4],t[5],t[6],t[7]};
        if(!(h[0]|h[1]|h[2]|h[3])) break;
        t[4]=t[5]=t[6]=t[7]=0;
        // t += h<<224 + h - h<<192 - h<<96.
        uint64_t tmp[8];
        // h<<224
        tmp[0]=tmp[1]=tmp[2]=0; tmp[3]=h[0]<<32;
        tmp[4]=(h[0]>>32)|(h[1]<<32);
        tmp[5]=(h[1]>>32)|(h[2]<<32);
        tmp[6]=(h[2]>>32)|(h[3]<<32);
        tmp[7]=h[3]>>32;
        u128 carry=0;
        for(int i=0;i<8;i++){ u128 cur=(u128)t[i]+tmp[i]+carry; t[i]=(uint64_t)cur; carry=cur>>64; }
        // +h
        carry=0;
        for(int i=0;i<4;i++){ u128 cur=(u128)t[i]+h[i]+carry; t[i]=(uint64_t)cur; carry=cur>>64; }
        for(int i=4;i<8 && carry;i++){ u128 cur=(u128)t[i]+carry; t[i]=(uint64_t)cur; carry=cur>>64; }
        // -h<<192
        uint64_t sub[8]={0}; sub[3]=h[0];sub[4]=h[1];sub[5]=h[2];sub[6]=h[3];
        u128 borrow=0;
        for(int i=0;i<8;i++){ u128 cur=(u128)t[i]-sub[i]-borrow; t[i]=(uint64_t)cur; borrow=(cur>>64)&1; }
        // -h<<96
        uint64_t sub2[8]={0};
        sub2[1]=h[0]<<32;
        sub2[2]=(h[0]>>32)|(h[1]<<32);
        sub2[3]=(h[1]>>32)|(h[2]<<32);
        sub2[4]=(h[2]>>32)|(h[3]<<32);
        sub2[5]=h[3]>>32;
        borrow=0;
        for(int i=0;i<8;i++){ u128 cur=(u128)t[i]-sub2[i]-borrow; t[i]=(uint64_t)cur; borrow=(cur>>64)&1; }
    }
    fe r={{t[0],t[1],t[2],t[3]}};
    // conditional subtract p
    fe s; u128 borrow=0;
    for(int i=0;i<4;i++){ u128 cur=(u128)r.v[i]-P.v[i]-borrow; s.v[i]=(uint64_t)cur; borrow=(cur>>64)&1; }
    int ge=1; for(int i=3;i>=0;i--){ if(r.v[i]>P.v[i]) break; if(r.v[i]<P.v[i]){ge=0;break;} }
    return ge?s:r;
}

// Montgomery arithmetic, R=2^256.
static fe Pminus2;
static const fe MONT_R = {{0x0000000000000001ULL,0xFFFFFFFF00000000ULL,0xFFFFFFFFFFFFFFFFULL,0x00000000FFFFFFFEULL}};
static const fe MONT_R2 = {0x0000000000000003ULL,0xFFFFFFFBFFFFFFFFULL,0xFFFFFFFFFFFFFFFEULL,0x00000004FFFFFFFDULL};
static uint64_t mont_p0inv = 1; // -p^{-1} mod 2^64 = 1 since p = ...ffffffff
static fe mont_mul(fe a, fe b){
    uint64_t t[9]={0};
    for(int i=0;i<4;i++){
        u128 carry=0;
        for(int j=0;j<4;j++){
            u128 cur=(u128)a.v[i]*b.v[j]+t[i+j]+carry;
            t[i+j]=(uint64_t)cur; carry=cur>>64;
        }
        int k=i+4;
        while(carry){ u128 cur=(u128)t[k]+carry; t[k]=(uint64_t)cur; carry=cur>>64; k++; }
    }
    for(int i=0;i<4;i++){
        uint64_t m=t[i]*mont_p0inv;
        u128 carry=0;
        for(int j=0;j<4;j++){
            u128 cur=(u128)m*P.v[j]+t[i+j]+carry;
            t[i+j]=(uint64_t)cur; carry=cur>>64;
        }
        int k=i+4;
        while(carry){ u128 cur=(u128)t[k]+carry; t[k]=(uint64_t)cur; carry=cur>>64; k++; }
    }
    // Result is t[4..8], 5 limbs. Subtract p if >=p (t[8] may be 1).
    fe r={{t[4],t[5],t[6],t[7]}};
    if(t[8]){
        // subtract p from the 5-limb value
        u128 borrow=0;
        for(int i=0;i<4;i++){ u128 cur=(u128)r.v[i]-P.v[i]-borrow; r.v[i]=(uint64_t)cur; borrow=(cur>>64)&1; }
        // t[8] is 1 and the borrow should be 1, so the result is
        // 2^256 + r - p, which is r - p mod 2^256. Since t[8]=1 and
        // the borrow is 1, the high bit cancels.
        return r;
    }
    fe s; u128 borrow=0;
    for(int i=0;i<4;i++){ u128 cur=(u128)r.v[i]-P.v[i]-borrow; s.v[i]=(uint64_t)cur; borrow=(cur>>64)&1; }
    int ge=1; for(int i=3;i>=0;i--){ if(r.v[i]>P.v[i]) break; if(r.v[i]<P.v[i]){ge=0;break;} }
    return ge?s:r;
}
static fe to_mont(fe a){ return mont_mul(a,MONT_R2); }
static fe from_mont(fe a){ fe one={{1,0,0,0}}; return mont_mul(a,one); }

static fe mont_pow_fe(fe a, fe e){
    fe r=MONT_R;
    for(int i=0;i<4;i++){ for(int b=0;b<64;b++){ if((e.v[i]>>b)&1) r=mont_mul(r,a); a=mont_mul(a,a);} }
    return r;
}
static fe mont_pow(fe a, uint64_t e){
    fe r=MONT_R; // 1 in Montgomery form
    while(e){ if(e&1) r=mont_mul(r,a); a=mont_mul(a,a); e>>=1; }
    return r;
}
static fe fe_pow(fe a, fe e){ fe r={{1,0,0,0}}; for(int i=0;i<4;i++){ for(int b=0;b<64;b++){ if((e.v[i]>>b)&1) r=fe_mul(r,a); a=fe_mul(a,a);} } return r; }
static fe fe_inv(fe a){ fe e=P; e.v[0]-=2; return fe_pow(a,e); }
static int fe_eq(fe a,fe b){for(int i=0;i<4;i++)if(a.v[i]!=b.v[i])return 0;return 1;}
static int fe_iszero(fe a){for(int i=0;i<4;i++)if(a.v[i])return 0;return 1;}
static fe fe_from_u64(uint64_t x){fe r={{x,0,0,0}};return r;}
static void fe_print(fe a){printf("%016llx%016llx%016llx%016llx",(unsigned long long)a.v[3],(unsigned long long)a.v[2],(unsigned long long)a.v[1],(unsigned long long)a.v[0]);}

// Point operations (affine, a=-3).
static fe A_neg3(){ fe r=P; r.v[0]-=3; return r; }
static int point_inf(fe x,fe y){return fe_iszero(x)&&fe_iszero(y);} // not used
static void point_add(fe x1,fe y1,fe x2,fe y2,fe *xo,fe *yo){
    if(fe_eq(x1,x2) && fe_eq(y1,y2)){
        // doubling
        fe num=fe_add(fe_mul(fe_from_u64(3),fe_mul(x1,x1)),A_neg3());
        fe den=fe_add(y1,y1);
        fe m=fe_mul(num,fe_inv(den));
        fe xr=fe_sub(fe_sub(fe_mul(m,m),x1),x2);
        fe yr=fe_sub(fe_mul(m,fe_sub(x1,xr)),y1);
        *xo=xr;*yo=yr;
    } else {
        fe m=fe_mul(fe_sub(y2,y1),fe_inv(fe_sub(x2,x1)));
        fe xr=fe_sub(fe_sub(fe_mul(m,m),x1),x2);
        fe yr=fe_sub(fe_mul(m,fe_sub(x1,xr)),y1);
        *xo=xr;*yo=yr;
    }
}
static void point_mul(uint64_t k, fe *xo, fe *yo){
    fe rx={{0,0,0,0}},ry={{0,0,0,0}}; int inf=1;
    fe bx=Gx,by=Gy;
    while(k){ if(k&1){ if(inf){rx=bx;ry=by;inf=0;} else point_add(rx,ry,bx,by,&rx,&ry);} point_add(bx,by,bx,by,&bx,&by); k>>=1; }
    *xo=rx;*yo=ry;
}
int main(int argc,char**argv){
    Pminus2=P; Pminus2.v[0]-=2;
    int d = argc>1?atoi(argv[1]):20;
    int M = (d+1)*(d+2)/2 + 10;
    // Compute x_k for k=1..M using point_mul (slow but okay for M~5000).
    fe *xs=malloc(sizeof(fe)*(M+1));
    for(int k=1;k<=M;k++){ fe x,y; point_mul(k,&x,&y); xs[k]=x; }
    // Build monomial list (i,j) with i+j<=d.
    int nm=(d+1)*(d+2)/2;
    int *mi=malloc(sizeof(int)*nm), *mj=malloc(sizeof(int)*nm);
    int idx=0; for(int i=0;i<=d;i++)for(int j=0;j<=d-i;j++){mi[idx]=i;mj[idx]=j;idx++;}
    // Build matrix rows for k=1..nm+5, columns monomials, plus rhs 0.
    // Find nullspace via Gaussian elimination mod p.
    fe **mat=malloc(sizeof(fe*)*(nm+5));
    for(int r=0;r<nm+5;r++){
        mat[r]=malloc(sizeof(fe)*nm);
        for(int c=0;c<nm;c++){
            fe kp=to_mont(fe_from_u64(r+1)), xp=to_mont(xs[r+1]);
            fe term=mont_mul(mont_pow(kp,mi[c]),mont_pow(xp,mj[c]));
            mat[r][c]=term;
        }
    }
    int row=0, *piv=malloc(sizeof(int)*nm);
    for(int c=0;c<nm && row<nm;c++){
        int p=-1; for(int r=row;r<nm;r++)if(!fe_iszero(mat[r][c])){p=r;break;}
        if(p<0)continue;
        fe *tmp=mat[row];mat[row]=mat[p];mat[p]=tmp;
        fe iv=mont_pow_fe(mat[row][c],Pminus2);
        for(int j=c;j<nm;j++)mat[row][j]=mont_mul(mat[row][j],iv);
        for(int r=row+1;r<nm;r++)if(!fe_iszero(mat[r][c])){
            fe f=mat[r][c];
            for(int j=c;j<nm;j++)mat[r][j]=fe_sub(mat[r][j],mont_mul(f,mat[row][j]));
        }
        piv[row]=c;row++;
    }
    if(row==nm){ printf("no relation degree %d\n",d); return 0; }
    // free column
    int free=-1; for(int c=0;c<nm;c++){int isp=0;for(int i=0;i<row;i++)if(piv[i]==c)isp=1;if(!isp){free=c;break;}}
    fe *sol=calloc(nm,sizeof(fe)); sol[free]=fe_from_u64(1);
    // back-substitute
    for(int i=row-1;i>=0;i--){ fe v=mat[i][free]; for(int j=piv[i]+1;j<nm;j++) v=fe_sub(v,mont_mul(mat[i][j],sol[j])); sol[piv[i]]=v; }
    // verify on remaining rows
    for(int r=nm;r<nm+5;r++){
        fe val={{0,0,0,0}};
        for(int c=0;c<nm;c++) val=fe_add(val,mont_mul(sol[c],mat[r][c]));
        if(!fe_iszero(val)){printf("verification failed\n");return 1;}
    }
    printf("relation degree %d terms %d\n",d,nm);
    for(int c=0;c<nm;c++)if(!fe_iszero(sol[c])){printf("(%d,%d) ",mi[c],mj[c]);fe_print(from_mont(sol[c]));printf("\n");}
    return 0;
}
