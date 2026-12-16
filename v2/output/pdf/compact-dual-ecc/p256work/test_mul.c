#define main relation_main
#include "relation_search.c"
#undef main
int main(){
    fe two=fe_from_u64(2), three=fe_from_u64(3);
    fe six=fe_mul(two,three);
    printf("2*3=");fe_print(six);printf("\n");
    fe x=Gx;
    fe x2=fe_mul(x,x);
    printf("x^2=");fe_print(x2);printf("\n");
    // Compare with Python x^2 mod p.
    return 0;
}
