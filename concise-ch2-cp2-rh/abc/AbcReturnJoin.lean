import AbcReturnSplit
import AbcReturnDecide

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

/-- A full return is an output of the paired motion at a count input.
    The same input works at every turn. -/
def AbcFullReturn (Q : X → X → Prop) (e o n : X) : Prop :=
  ∃ x, rc_count Q e o x ∧ ∀ i, Turn Q e o i → AbcColumnMotion Q e i x n

theorem abc_return_read (w : rw_marked Q e o f M D P) :
    AbcFullReturn Q e o n ↔
      ∃ x a, rc_count Q e o x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n := by
  constructor
  · rintro ⟨x,hx,all⟩
    obtain ⟨i,hi⟩ := turn_exists w
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    exact ⟨x,a,hx,xx,((abc_column_motion w hi hx xx).2 n).mp (all i hi)⟩
  rintro ⟨x,a,hx,xx,an⟩
  exact ⟨x,hx,fun _ hi => ((abc_column_motion w hi hx xx).2 n).mpr an⟩

theorem abc_return_positive (w : rw_marked Q e o f M D P) (ret : AbcFullReturn Q e o n) :
    rc_count Q e o n ∧ (¬ SameRow Q n o) := by
  obtain ⟨_,_,hx,xx,an⟩ := (abc_return_read w).mp ret
  have ha := count_mul w hx hx xx
  exact ⟨rc_succ ha an,roc_live w ha an⟩

theorem abc_return_root (w : rw_marked Q e o f M D P) :
    TurnRoot Q e o d ↔ ∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o d n := by
  constructor
  · rintro ⟨x,a,n,hx,xx,an,dn⟩
    exact ⟨n,(abc_return_read w).mpr ⟨x,a,hx,xx,an⟩,dn⟩
  rintro ⟨n,ret,dn⟩
  obtain ⟨x,a,hx,xx,an⟩ := (abc_return_read w).mp ret
  exact ⟨x,a,n,hx,xx,an,dn⟩

/-- The two moduli can overlap. First separate them into coprime
    divisors whose product covers both. Only these divisors have
    prescribed input residues. -/
theorem abc_return_join (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (left : TurnRoot Q e o a) (right : TurnRoot Q e o b) :
    ∃ n, AbcFullReturn Q e o n ∧ CountDvd Q e o a n ∧ CountDvd Q e o b n := by
  obtain ⟨u,v,t,hu,hv,ua,vb,cop,uv,at',bt⟩ := abc_return_split w ha hb na nb
  have nu : ¬ SameRow Q u o := by
    obtain ⟨_,_,mul⟩ := ua
    exact fun uo => na ((am_zero w mul).mpr (.inl uo))
  have nv : ¬ SameRow Q v o := by
    obtain ⟨_,_,mul⟩ := vb
    exact fun vo => nb ((am_zero w mul).mpr (.inl vo))
  obtain ⟨x,g,i,hx,xx,gi,ai⟩ := left
  obtain ⟨y,h,j,hy,yy,hj,bj⟩ := right
  obtain ⟨z,hz,zx,zy⟩ := crt_exists w hu hv nu nv cop hx hy
  obtain ⟨l,_,zz⟩ := cd_mul w hz hz
  obtain ⟨n,ln⟩ := (an_group w).reversible.toProbeSum.total l e
  have un := abc_return_move w hu nu hx hz (residue_symm zx) xx zz gi ln (cd_trans w ua ai)
  have vn := abc_return_move w hv nv hy hz (residue_symm zy) yy zz hj ln (cd_trans w vb bj)
  have tn := crt_product_dvd w hu hv uv cop un vn
  exact ⟨n,(abc_return_read w).mpr ⟨z,l,hz,zz,ln⟩,cd_trans w at' tn,cd_trans w bt tn⟩

#print axioms AbcFullReturn
#print axioms abc_return_read
#print axioms abc_return_positive
#print axioms abc_return_root
#print axioms abc_return_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
