#define main relation_main
#include "relation_search.c"
#undef main
int main(){
    fe x=Gx;
    fe xm=to_mont(x);
    fe y=from_mont(xm);
    printf("x ");fe_print(x);printf("\n");
    printf("xm ");fe_print(xm);printf("\n");
    printf("y ");fe_print(y);printf("\n");
    printf("equal %d\n",fe_eq(x,y));
    return 0;
}
