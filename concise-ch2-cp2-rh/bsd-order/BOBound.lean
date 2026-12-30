import BOLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g A B E F J N T U V W Y Z : X}
variable {L₀ R₀ : X → Prop}

/-- Move one unit from the remaining rows to the recorded length. -/
theorem bo_transfer (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s e t) (uv : IntrinsicSum Q u v b) (sb : IntrinsicSum Q s b z)
    (au : IntrinsicSum Q a e u) (av : IntrinsicSum Q a v y) : IntrinsicSum Q t y z := by
  have yb := (rc_add_step w au (an_swap w av)).mp (an_swap w uv)
  obtain ⟨h,sy⟩ := (an_group w).reversible.toProbeSum.total s y
  have hz := (rc_add_step w yb sy).mp sb
  exact an_swap w ((rc_add_step w st (an_swap w sy)).mpr hz)

/-- A choice uses one new divisor label on exactly one of the sides.
    The counts of unused labels and the length add back to the same
    value throughout the chain. -/
theorem bo_balance (w : rw_marked Q e o f M D P) (nj : ¬ SameRow Q J o)
    (laws : BOArithmetic Q e o n q a d c A J)
    (left : ∀ r, BOLeft Q e o d c r → ZRational Q e o r ∧ ∃ g, BOLabel Q e o J e r g)
    (right : ∀ r, BORight Q e o A J r → ZRational Q e o r ∧ ∃ g, BOLabel Q e o J F r g)
    (init : BNBase Q e o a F)
    (stockL : BOStock Q e o J (BNBase Q e o q) x)
    (stockR : BOStock Q e o J (BNBase Q e o a) x) (xx : IntrinsicSum Q x x z)
    (chain : BOChain Q e o q a d c A J s L₀ R₀) :
    ∃ u v b, BOStock Q e o J L₀ u ∧ BOStock Q e o J R₀ v ∧
      IntrinsicSum Q u v b ∧ IntrinsicSum Q s b z := by
  let test := fun i L R => BOChain Q e o q a d c A J i L R ∧ R F ∧
    ∃ u v b, BOStock Q e o J L u ∧ BOStock Q e o J R v ∧
      IntrinsicSum Q u v b ∧ IntrinsicSum Q i b z
  refine (chain test ?_ ?_ ?_).2.2
  · intro i io
    exact ⟨bo_chain_start io,init,x,x,z,stockL,stockR,xx,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
  · rintro i j L R r ⟨path,rf,u,v,b,ul,vr,uv,ib⟩ ij pt miss
    obtain ⟨hr,g,label⟩ := left r pt
    have law := (laws.1 i L R path).2.1
    have one := law.1 e ⟨e,zr_whole w (.inl (count_one w)),am_one_left⟩
    obtain ⟨h,hu,short⟩ := bo_consume w nj ul law one hr pt.1 label miss
    obtain ⟨y,hv⟩ := (an_group w).reversible.toProbeSum.total h v
    exact ⟨bo_left path ij pt miss,rf,h,v,y,short,vr,hv,bo_transfer w ij uv ib hu hv⟩
  rintro i j L R r ⟨path,rf,u,v,b,ul,vr,uv,ib⟩ ij pt miss
  obtain ⟨hr,g,label⟩ := right r pt
  have law := (laws.1 i L R path).2.2
  obtain ⟨h,hv,short⟩ := bo_consume w nj vr law rf hr pt.1 label miss
  obtain ⟨y,hu⟩ := (an_group w).reversible.toProbeSum.total h u
  exact ⟨bo_right path ij pt miss,.inl rf,u,h,y,ul,short,an_swap w hu,
    bo_transfer w ij (an_swap w uv) ib hv hu⟩

def BOBound (Q : X → X → Prop) (e o q a d c A J : X) : Prop :=
  ∃ b y x z, DivisorRead Q e o J b y ∧ rc_count Q e o x ∧ IntrinsicSum Q x e b ∧
    IntrinsicSum Q x x z ∧ ∀ s, BOIndependent Q e o q a d c A J s → Within Q e o s z

theorem bo_bound (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (three : CountPrime Q e o q) (qa : IntrinsicSum Q q a o)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J) (jf : IntrinsicSum Q J F o)
    (laws : BOArithmetic Q e o n q a d c A J)
    (arith : BWArithmetic Q e o n q a j k d c u A J E F)
    (points : BTPoints Q e o n q j k d c W u A J) : BOBound Q e o q a d c A J := by
  have hj := count_mul w (count_mul w three.1 hd qd) hd Ad
  have nj := aq_live w Ad (aq_live w qd three.2.1 nd) nd
  obtain ⟨b,y,read,hb,_,_⟩ := divisor_read_exists w hj nj
  have nb : ¬ SameRow Q b o := by
    have de : CountDvd Q e o e J := ⟨J,hj,am_one_left⟩
    have seen : BQSeen Q e o (fun x => CountDvd Q e o x J) J e :=
      ⟨count_one w,am_one_live w,divisor_within w (count_one w) nj de,de⟩
    obtain ⟨_,_,next,step⟩ := bt_take w read.2
      (fun _ _ h xy => cd_move w h xy am_refl) seen
    exact roc_live w (count_read_counts w next).2.1 step
  obtain ⟨x,hx,xb⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨z,xx⟩ := (an_group w).reversible.toProbeSum.total x x
  refine ⟨b,y,x,z,read,hx,xb,xx,?_⟩
  rintro s ⟨L,R,path⟩
  obtain ⟨left,right⟩ := bo_labels w hd arith points
  have neg := bo_negative w hd three.1 qa qd Ad jf
  have start : BOChain Q e o q a d c A J o (BNBase Q e o q) (BNBase Q e o a) :=
    bo_chain_start am_refl
  obtain ⟨_,l,r⟩ := laws.1 _ _ _ start
  obtain ⟨u,v,t,ul,vr,uv,st⟩ := bo_balance w nj laws left right neg
    (bo_stock w hj read l xb) (bo_stock w hj read r xb) xx path
  exact ⟨t,count_add w ul.1 vr.1 uv,st⟩

#print axioms bo_transfer
#print axioms bo_balance
#print axioms BOBound
#print axioms bo_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
