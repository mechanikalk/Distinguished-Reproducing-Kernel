import SignedChartAction
import RowAreaDegree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Comparison with the older two-stage construction. The first
    reproduction in that construction is now an output of the chart. -/
theorem hs_chart_action_iff (w : rw_marked Q e o f M D P) (h : hs_sign Q o sign x x') :
    hs_chart_action Q e o sign x y v u ↔ rf_action Q (hs_label_move Q e) x' y v u := by
  obtain ⟨a,p,_⟩ := ap_total w x y
  obtain ⟨c,r,_⟩ := ap_total w x' y
  obtain ⟨q,_,shift,_⟩ := ah_sum w am_unit r.1
  have lev : hs_pair Q e o sign e x e y q :=
    (hs_affine w).mpr ⟨a,c,p,hs_signed_pair w h p r,shift⟩
  have rule := (rax_admission w).mp (hs_label_admitted w)
  apply (hs_chart_factor w h lev).trans
  exact ⟨fun ⟨j,mv,qu⟩ => ⟨j,mv,(raq_first w (raq_link w) rule r shift).mpr qu⟩,
    fun ⟨j,mv,read⟩ => ⟨j,mv,(raq_first w (raq_link w) rule r shift).mp read⟩⟩

theorem hs_chart_read (w : rw_marked Q e o f M D P) (h : hs_sign Q o sign x x') :
    rf_reproduce Q (hs_chart_action Q e o sign x y) a b ↔
      rf_reproduce Q (rf_action Q (hs_label_move Q e) x' y) a b := by
  constructor
  · intro r k u v l t
    exact r ((hs_chart_action_iff w h).mpr l) ((hs_chart_action_iff w h).mpr t)
  intro r k u v l t
  exact r ((hs_chart_action_iff w h).mp l) ((hs_chart_action_iff w h).mp t)

theorem hs_chart_compact (w : rw_marked Q e o f M D P) :
    rf_reproduce Q (hs_chart_action Q e o true x y) e z ↔ ac_compact Q e o x y z := by
  have h : hs_sign Q o true x x := am_refl
  exact (hs_chart_read w h).trans (raq_compact w ((rax_admission w).mp (hs_label_admitted w)))

theorem hs_chart_partner (w : rw_marked Q e o f M D P) :
    rf_inverse Q (hs_chart_action Q e o false x y) e z ↔ ac_partner Q e o x y z := by
  obtain ⟨x',xx',_⟩ := (an_group w).inverse x
  have h : hs_sign Q o false x x' := xx'
  have rule := (rax_admission w).mp (hs_label_admitted w)
  obtain ⟨t,p,_⟩ := (ac_total w x' y).1
  have reverse : rf_inverse Q (hs_chart_action Q e o false x y) e z ↔
      rf_inverse Q (rf_action Q (hs_label_move Q e) x' y) e z := by
    constructor
    · rintro (⟨oz,r⟩|r)
      · exact .inl ⟨oz,(hs_chart_read w h).mp r⟩
      exact .inr ((hs_chart_read w h).mp r)
    rintro (⟨oz,r⟩|r)
    · exact .inl ⟨oz,(hs_chart_read w h).mpr r⟩
    exact .inr ((hs_chart_read w h).mpr r)
  exact reverse.trans ((raq_inverse w rule p).trans (ac_dual_iff w xx' p).symm)

/-- One ordered comparison of the chart action on each face.
    Neither a power nor a cut schedule appears on the right. -/
theorem hs_chart_return :
    rax_solution Q e K L ↔ ∃ o f M D P, rw_marked Q e o f M D P ∧
      (∀ x y z, K x y z ↔ rf_reproduce Q (hs_chart_action Q e o true x y) e z) ∧
      (∀ x y z, L x y z ↔ rf_inverse Q (hs_chart_action Q e o false x y) e z) := by
  apply (rax_solution_iff.trans au_criterion).trans
  constructor
  · rintro ⟨o,f,M,D,P,w,k,l⟩
    exact ⟨o,f,M,D,P,w,fun x y z => (k x y z).trans (hs_chart_compact w).symm,
      fun x y z => (l x y z).trans (hs_chart_partner w).symm⟩
  rintro ⟨o,f,M,D,P,w,k,l⟩
  exact ⟨o,f,M,D,P,w,fun x y z => (k x y z).trans (hs_chart_compact w),
    fun x y z => (l x y z).trans (hs_chart_partner w)⟩

/-- Within the counted power candidates, matching the two chart
    observations separately forces both counts to be terminal. -/
theorem hs_chart_counts (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o)
    (forward : rf_reproduce Q (hs_chart_action Q e o true e e) e u)
    (backward : rf_inverse Q (hs_chart_action Q e o false n e) e v) :
    (rgc_eval Q e o a e e u ↔ rd_terminal Q e o a) ∧
    (rgc_partner Q e o b n e v ↔ rd_terminal Q e o b) := by
  have rule := (rax_admission w).mp (hs_label_admitted w)
  exact ⟨raq_forward_count w rule ((raq_compact w rule).mpr ((hs_chart_compact w).mp forward)),
    raq_reverse_count w rule en ((raq_partner w rule).mpr ((hs_chart_partner w).mp backward))⟩

#print axioms hs_chart_action_iff
#print axioms hs_chart_read
#print axioms hs_chart_compact
#print axioms hs_chart_partner
#print axioms hs_chart_return
#print axioms hs_chart_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
