import OPSoloLocal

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


/-- At every input of one mark, compare the original norm both
    with the new norm and with its input. The first common part
    is the least prime through the cutoff. The second records all
    the other factors through that cutoff. -/
def OPSoloRow (Q : X → X → Prop) (e o d p y a : X) : Prop :=
  ∀ x i n, rc_count Q e o x → CountDvd Q e o d x → Smaller Q e o x p →
    am_mul Q e o x x i → IntrinsicSum Q i e n → CountDvd Q e o p n →
    ∃ r t, CountPrime Q e o r ∧ rc_count Q e o t ∧
      (∀ c, CountPrime Q e o c → Within Q e o c x → CountDvd Q e o c n → Within Q e o r c) ∧
      ∀ j, rc_count Q e o j →
        ((Within Q e o j x ∧ CountDvd Q e o j n ∧ CountDvd Q e o j a) ↔ CountDvd Q e o j r) ∧
        ((Within Q e o j x ∧ CountDvd Q e o j n ∧ CountDvd Q e o j y) ↔ CountDvd Q e o j t)

/-- One input below the product of the marks. No reference to
    their cofactors occurs in the measurement. -/
def OPSoloWindow (Q : X → X → Prop) (e o d v : X) (S : X → Prop) : Prop :=
  ∃ y i a, rc_count Q e o y ∧ Smaller Q e o y v ∧ am_mul Q e o y y i ∧
    IntrinsicSum Q i e a ∧ ∀ p, S p → OPSoloRow Q e o d p y a

/-- A unit cofactor cannot furnish the positive prime reading. -/
theorem op_solo_miss {S : X → Prop} (w : rw_marked Q e o f M D P)
    (unit : ∃ p, S p ∧ OPNestRead Q e o d b p e) : ¬ OPSoloWindow Q e o d v S := by
  rintro ⟨_,_,_,_,_,_,_,each⟩
  obtain ⟨p,sp,hp,he,x,i,n,hx,_,dx,xp,xx,ie,pe⟩ := unit
  obtain ⟨r,_,hr,_,_,read⟩ := each p sp x i n hx dx xp xx ie ⟨e,he,pe⟩
  obtain ⟨rx,rn,_⟩ := (read r hr.1).1.mpr (cd_self w hr.1)
  obtain ⟨v,hv,rv⟩ := (op_trio_below w hp hx xp xx ie he pe hr.1).mp ⟨rx,rn⟩
  exact hr.2.2.1 (factor_one w hr.1 hv rv).1

/-- The complementary gcds give the two readings for every
    representative of the mark, including the original one. -/
theorem op_solo_row (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (pq : OPNestRead Q e o d b p q) (hr : CountPrime Q e o r)
    (least : ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Within Q e o r c)
    (first : CountGCD Q e o a q r) (other : CountGCD Q e o y q t)
    (eq : SameRow Q p z) : OPSoloRow Q e o d z y a := by
  intro x i n hx dx xz xx ie zn
  obtain ⟨hp,hq,g,h,l,hg,_,dg,gp,gg,he,pl⟩ := pq
  obtain ⟨v,hv,zv⟩ := zn
  have qv := op_nest_threshold_unique w two hp eq hg dg gp gg he hq pl hx dx xz xx ie hv zv
  obtain ⟨s,hs,ns,xs⟩ := xz
  have xp : Smaller Q e o x p := ⟨s,hs,ns,(ag_rows w am_refl am_refl (am_rev eq)).mp xs⟩
  have pn := am_move w zv (am_rev eq) (am_rev qv) am_refl
  refine ⟨r,t,hr,other.1,fun c hc cx cn => least c hc
    ((op_trio_below w hp hx xp xx ie hq pn hc.1).mp ⟨cx,cn⟩),?_⟩
  intro j hj
  have below := op_trio_below w hp hx xp xx ie hq pn hj
  have part {u v : X} (test : CountGCD Q e o u q v) :
      (Within Q e o j x ∧ CountDvd Q e o j n ∧ CountDvd Q e o j u) ↔ CountDvd Q e o j v := by
    constructor
    · rintro ⟨jx,jn,ju⟩
      exact count_greatest w test hj ju (below.mp ⟨jx,jn⟩)
    intro jv
    have hit := below.mpr (cd_trans w jv test.2.2.1)
    exact ⟨hit.1,hit.2,cd_trans w jv test.2.1⟩
  exact ⟨part first,part other⟩

#print axioms OPSoloRow
#print axioms OPSoloWindow
#print axioms op_solo_miss
#print axioms op_solo_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
