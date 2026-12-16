#define main relation_main
#include "relation_search.c"
#undef main
int main(){
    // Test reduction of 2^256: should be 2^224 - 2^192 - 2^96 + 1.
    fe a={{0,0,0,0}};
    // Can't represent 2^256 in fe, so test fe_mul of two values whose
    // product is known. Test p-1 squared mod p = 1.
    fe pm1=P; pm1.v[0]-=1;
    fe r=fe_mul(pm1,pm1);
    printf("p-1 squared mod p = ");fe_print(r);printf("\n");
    // Test p-2 squared mod p = 4.
    fe pm2=P; pm2.v[0]-=2;
    r=fe_mul(pm2,pm2);
    printf("p-2 squared mod p = ");fe_print(r);printf("\n");
    return 0;
}
