#define main relation_main
#include "relation_search.c"
#undef main
int main(){
    // Test B and G are on curve: y^2 = x^3 -3x + b.
    fe x=Gx,y=Gy;
    fe lhs=fe_mul(y,y);
    fe rhs=fe_add(fe_sub(fe_mul(fe_mul(x,x),x),fe_mul(fe_from_u64(3),x)),Bc);
    printf("on curve %d\n",fe_eq(lhs,rhs));
    // Test mul(2) x against known value from Python.
    fe x2,y2; point_mul(2,&x2,&y2);
    printf("x2 ");fe_print(x2);printf("\n");
    // Expected from Python: x([2]G)
    return 0;
}
