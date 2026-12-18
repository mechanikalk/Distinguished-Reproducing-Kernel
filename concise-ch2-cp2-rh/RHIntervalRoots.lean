import RHIntervalSplit
import RHDeletionSkew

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

variable {K L : X → X → X → Prop} {g h : X}

variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Split any monic quadratic on the recovered axis. Take a square
    root of s²−4n and solve for the two entries with prescribed sum
    and difference. Cancellation of two doublings recovers uv=n. -/
theorem interval_roots (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rs : Aligned Q e s) :
    ∃ u v, Aligned Q e v ∧ IntrinsicSum Q u v s ∧ am_mul Q e o u v n := by
  have group := an_group w
  obtain ⟨b,rb,nb,_⟩ := ah_sum w rn rn
  obtain ⟨c,rc,bc,_⟩ := ah_sum w rb rb
  obtain ⟨a,ss,_⟩ := am_total w rs s
  obtain ⟨h,ch⟩ := group.reversible.onto c a
  obtain ⟨d,rd,dd⟩ := rr_root w (az_diff_axis w rc (am_closed w ss rs) ch)
  obtain ⟨q,dq⟩ := group.reversible.onto d s
  obtain ⟨t,rt,ee,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨u,ut⟩ := ap_divide w rt (az_diff_axis w rd rs dq) (ri_two_live w ee)
  have ru := ad_axis w ut
  have uu := (ri_double w ee).mp (aq_comm w ut rt)
  obtain ⟨v,rv,ud,_⟩ := ah_sum w ru rd
  have sum := az_rotate w uu ud (an_swap w dq)
  obtain ⟨m,uv,_⟩ := am_total w ru v
  obtain ⟨i,mi⟩ := group.reversible.toProbeSum.total m m
  obtain ⟨j,ij⟩ := group.reversible.toProbeSum.total i i
  have eq := root_discriminant w uv ud sum mi ij ss dd
  have jc := group.cancel (an_swap w eq) (an_swap w ch) am_refl
  have mn := ri_half_unique w mi nb (ri_half_unique w ij bc jc)
  exact ⟨u,v,rv,sum,am_move w uv am_refl am_refl mn⟩

/-- The paired coefficient y and the nonzero reference x determine
    the shift z by n y+z x=0, then the center s=n+z+1. No choice of
    either quadratic root occurs in this length measurement. -/
def CoefficientLength (Q : X → X → Prop) (e o n x y l : X) :=
  ∃ z j s, CoefficientShift Q e o n x y z ∧ IntrinsicSum Q n z j ∧
    IntrinsicSum Q j e s ∧ IntervalReading Q e o n s l

theorem coefficient_length_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rx : Aligned Q e x) (nx : ¬ SameRow Q x o)
    (left : CoefficientLength Q e o n x y l) (right : CoefficientLength Q e o n x y m) :
    l = m := by
  obtain ⟨z,j,s,⟨r,t,ny,zx,rt⟩,nz,js,hl⟩ := left
  obtain ⟨Z,J,S,⟨R,T,ny',Zx,RT⟩,nZ,JS,hm⟩ := right
  have eq := an_unique w ((ag_rows w (am_congr w ny ny' am_refl am_refl) am_refl am_refl).mp rt) RT
  have zZ := (am_cancel w nx (aq_comm w zx rx) (aq_comm w Zx rx)).mpr eq
  have jJ := (an_group w).single ((ag_rows w am_refl zZ am_refl).mp nz) nZ
  have sS := (an_group w).single ((ag_rows w jJ am_refl am_refl).mp js) JS
  have rs := an_sum_axis w (an_sum_axis w (ad_axis w ny') (ad_axis w Zx) nZ) am_unit JS
  have same : s = S := pin (rw_exact pin rs) sS
  cases same
  exact interval_unique w pin hl hm

theorem interval_from_shift (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pn : ro_positive Q e o n) (shift : CoefficientShift Q e o n x y z)
    (rv : Aligned Q e v) (split : SplitAt Q e o n z u v) :
    ∃ s l, CoefficientLength Q e o n x y l ∧ IntervalResult Q e o n u v s l := by
  obtain ⟨uv,j,a,nz,ja,ua⟩ := split
  obtain ⟨s,l,h⟩ := interval_from_split w pin pn rv uv
  have js := (ag_rows w am_refl am_refl ((an_group w).single ua h.1)).mp ja
  exact ⟨s,l,⟨z,j,s,shift,nz,js,h.2.1⟩,h⟩

/-- A coefficient alone supplies its two roots. All root orderings give
    the same reading and the same criterion for self-adjoint pairing. -/
def CoefficientResult (Q : X → X → Prop) (e o n x y l : X) :=
  CoefficientLength Q e o n x y l ∧ (∀ t, CoefficientLength Q e o n x y t → t = l) ∧
  (∃ g, IntrinsicSum Q e g l ∧ ro_real_square Q e o g) ∧
  (∃ z u v, CoefficientShift Q e o n x y z ∧ Aligned Q e v ∧ SplitAt Q e o n z u v) ∧
  ∀ z u v, CoefficientShift Q e o n x y z → Aligned Q e v → SplitAt Q e o n z u v →
    (∃ s, IntervalResult Q e o n u v s l) ∧ (l = e ↔ am_star Q e o u v)

theorem interval_coefficient (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pn : ro_positive Q e o n) (rx : Aligned Q e x) (nx : ¬ SameRow Q x o) (ry : Aligned Q e y) :
    ∃ l, CoefficientResult Q e o n x y l := by
  have nn := ro_self w pn.1
  obtain ⟨z,rz,shift,_⟩ := coefficient_shift w pin k' l' nn pn.2 rx nx ry
  obtain ⟨j,rj,nz,_⟩ := ah_sum w (am_star_axis w nn) rz
  obtain ⟨s,rs,js,_⟩ := ah_sum w rj am_unit
  obtain ⟨u,v,rv,sum,uv⟩ := interval_roots w (am_star_axis w nn) rs
  have sp : SplitAt Q e o n z u v := ⟨uv,j,s,nz,js,sum⟩
  obtain ⟨_,l,hl,read⟩ := interval_from_shift w pin pn shift rv sp
  refine ⟨l,hl,fun _ h => coefficient_length_unique w pin rx nx h hl,
    read.2.2.2.2.1,⟨z,u,v,shift,rv,sp⟩,?_⟩
  intro Z U V h rV split
  obtain ⟨a,t,ht,result⟩ := interval_from_shift w pin pn h rV split
  have same := coefficient_length_unique w pin rx nx ht hl
  cases same
  exact ⟨⟨a,result⟩,result.2.2.2.2.2⟩

#print axioms interval_roots
#print axioms CoefficientLength
#print axioms coefficient_length_unique
#print axioms interval_from_shift
#print axioms CoefficientResult
#print axioms interval_coefficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
