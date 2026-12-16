#define main relation_main
#include "relation_search.c"
#undef main
// Search for F(k,x)=sum_{j=0}^m A_j(k) x^j=0, deg A_j<=d.
int main(int argc,char**argv){
    int m=argc>1?atoi(argv[1]):1;
    int d=argc>2?atoi(argv[2]):100;
    int nm=(m+1)*(d+1);
    int rows=nm+10;
    Pminus2=P; Pminus2.v[0]-=2;
    // Compute x_k for k=1..rows.
    fe *xs=malloc(sizeof(fe)*(rows+1));
    for(int k=1;k<=rows;k++){ fe x,y; point_mul(k,&x,&y); xs[k]=x; }
    // Build matrix rows x columns, columns indexed by (j,i): j*x^j? The
    // relation is sum_j A_j(k) x^j = sum_{j,i} a_{j,i} k^i x^j.
    fe **mat=malloc(sizeof(fe*)*rows);
    for(int r=0;r<rows;r++){
        mat[r]=malloc(sizeof(fe)*nm);
        fe kp=to_mont(fe_from_u64(r+1)), xp=to_mont(xs[r+1]);
        for(int j=0;j<=m;j++){
            fe xpow=mont_pow(xp,j);
            for(int i=0;i<=d;i++){
                mat[r][j*(d+1)+i]=mont_mul(mont_pow(kp,i),xpow);
            }
        }
    }
    // Gaussian elimination on the first nm rows.
    int row=0,*piv=malloc(sizeof(int)*nm);
    for(int c=0;c<nm && row<nm;c++){
        int p=-1;for(int r=row;r<nm;r++)if(!fe_iszero(mat[r][c])){p=r;break;}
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
    if(row==nm){printf("no relation m=%d d=%d\n",m,d);return 0;}
    int free=-1;for(int c=0;c<nm;c++){int isp=0;for(int i=0;i<row;i++)if(piv[i]==c)isp=1;if(!isp){free=c;break;}}
    fe *sol=calloc(nm,sizeof(fe));sol[free]=fe_from_u64(1);
    for(int i=row-1;i>=0;i--){fe v=mat[i][free];for(int j=piv[i]+1;j<nm;j++)v=fe_sub(v,mont_mul(mat[i][j],sol[j]));sol[piv[i]]=v;}
    // verify on extra rows
    for(int r=nm;r<rows;r++){
        fe val={{0,0,0,0}};
        for(int c=0;c<nm;c++)val=fe_add(val,mont_mul(sol[c],mat[r][c]));
        if(!fe_iszero(val)){printf("verification failed\n");return 1;}
    }
    printf("relation m=%d d=%d terms %d\n",m,d,nm);
    for(int j=0;j<=m;j++)for(int i=0;i<=d;i++){int c=j*(d+1)+i;if(!fe_iszero(sol[c])){printf("x^%d k^%d ",j,i);fe_print(from_mont(sol[c]));printf("\n");}}
    return 0;
}
