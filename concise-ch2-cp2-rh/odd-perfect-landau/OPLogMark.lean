import OPLogRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- One mark records both scaled comparisons on the same input as the
    squarefree norm and the test for a unit cofactor. -/
def OPLogMark (Q : X → X → Prop) (e o d b R Z A B p q : X) : Prop :=
  CountPrime Q e o p ∧ rc_count Q e o q ∧ ∃ x a n y z, rc_count Q e o x ∧
    Smaller Q e o b x ∧ Smaller Q e o A x ∧ Within Q e o x B ∧ CountDvd Q e o d x ∧
    Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n ∧
    am_mul Q e o R x y ∧ Smaller Q e o y p ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
    Within Q e o x Z ∧ OPClean Q e o n ∧ (CountPrime Q e o n ↔ SameRow Q q e)

theorem op_log_mark {R Z A B : X} (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hR : rc_count Q e o R)
    (ru : am_mul Q e o R u v) (ud : Within Q e o u Z) (bu : Within Q e o B u)
    (hp : CountPrime Q e o p) (vp : Smaller Q e o v p)
    (hq : rc_count Q e o q) (clean : OPClean Q e o q)
    (int : OPSpaceAt Q e o d b A B p q) : OPLogMark Q e o d b R Z A B p q := by
  obtain ⟨x,a,n,hx,bx,ax,xb,dx,xp,xx,ae,pq⟩ := int
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  obtain ⟨y,z,rx,yp,rq,zx,xZ⟩ :=
    op_log_read w hR ru ud hp vp hx nx (within_trans w xb bu) xx ae hq pq
  obtain ⟨_,miss,_,test⟩ := op_large w hx nx xx ae hp xp hq pq
  exact ⟨hp,hq,x,a,n,y,z,hx,bx,ax,xb,dx,xp,xx,ae,pq,rx,yp,rq,zx,xZ,
    (op_clean_norm w hp hq pq miss).mp clean,test⟩

theorem op_log_copy {R Z F B : X} (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hR : rc_count Q e o R)
    (ru : am_mul Q e o R u v) (ud : Within Q e o u Z)
    (hF : rc_count Q e o F) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (bb : am_mul Q e o b b a) (be : IntrinsicSum Q a e B) (le : Within Q e o B v)
    (hq : rc_count Q e o q) (clean : OPClean Q e o q)
    (hit : OPNestHit Q e o F k v p q) : OPLogMark Q e o d b R Z o Z p q := by
  obtain ⟨hp,vp,i,x,c,n,band,fi,xx,ce,pq⟩ := hit
  have hx := count_mul w hF band.1 fi
  have xu := op_within_mul w hF band.2.2 fi fk
  have xp := op_limit_strict w hx hp.1 (within_trans w xu uv) vp
  have bx := op_space_above w hb hx bb be le hp vp hq xx ce pq
  have ox := op_limit_strict w (rc_null am_refl) hx
    ⟨b,hb,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩ bx
  have int : OPSpaceAt Q e o d b o u p q :=
    ⟨x,c,n,hx,bx,ox,xu,cd_trans w df ⟨i,band.1,fi⟩,xp,xx,ce,pq⟩
  obtain ⟨_,_,x',a',n',y,z,hx',bx',ox',_,dx',xp',sq,ae,prod,rx,yp,rq,zx,xZ,rest⟩ :=
    op_log_mark w hb hR ru ud ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ hp vp hq clean int
  exact ⟨hp,hq,x',a',n',y,z,hx',bx',ox',xZ,dx',xp',sq,ae,prod,rx,yp,rq,zx,xZ,rest⟩

#print axioms OPLogMark
#print axioms op_log_mark
#print axioms op_log_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
