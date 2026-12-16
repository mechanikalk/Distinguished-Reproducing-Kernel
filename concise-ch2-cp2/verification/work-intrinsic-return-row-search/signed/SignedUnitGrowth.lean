import CoordStep
import TrackScheduleBase
import ReleaseBatch
import RowAreaReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- On the positive axis a compact unit-column evaluation first
    adds one and then cubes. Each of the two changes is strict. -/
theorem hs_unit_rise (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (hit : ac_compact Q e o x e y) :
    ro_positive Q e o y ∧ ro_less Q e o x y := by
  obtain ⟨t,et⟩ := (an_group w).reversible.toProbeSum.total e x
  have pe := ro_unit w
  have pt := ro_rise w pe.1 px et
  obtain ⟨a,cube⟩ := cq_eval w pt
  have read : ac_compact Q e o x e a := by
    obtain ⟨b,tt,tb⟩ := cube
    exact ⟨x,ap_scalar w (cq_axis w px),t,b,et,tt,tb⟩
  have ay := ac_compact_unique w read hit
  have xt : ro_less Q e o x t := ⟨e,pe,an_swap w et⟩
  have ta := (cq_grow w pt cube).1 ⟨x,px,et⟩
  exact ⟨ro_pos_transfer w (cq_pos w pt cube) ay,
    ro_lt_rows w (ro_trans w xt ta) am_refl ay⟩

/-- Finite insertions suffice. No order on arbitrary rows, choice
    of representatives, or maximum of a set is needed. -/
theorem hs_unit_escape (w : rw_marked Q e o f M D P) {S T : X → Prop}
    (fin : Release.Batch S)
    (step : ∀ a, S a → ro_positive Q e o a →
      ∃ b, T b ∧ ro_positive Q e o b ∧ ro_less Q e o a b)
    (start : T x) (px : ro_positive Q e o x) :
    ∃ y, T y ∧ ∀ z, S z → ¬ SameRow Q z y := by
  obtain ⟨U,batch,eq⟩ := fin
  let prop (A : X → Prop) := (∀ z, A z → S z) → ∀ i, T i → ro_positive Q e o i →
    ∃ j, T j ∧ ro_positive Q e o j ∧ (SameRow Q i j ∨ ro_less Q e o i j) ∧
      ∀ z, A z → ¬ SameRow Q z j
  have all : prop U := by
    refine batch prop (fun _ i ti pi => ⟨i,ti,pi,.inl am_refl,fun _ h => h.elim⟩) ?_
    intro A a ih incl i ti pi
    have sub : ∀ z, A z → S z := fun z h => incl z (.inl h)
    obtain ⟨j,tj,pj,ij,out⟩ := ih sub i ti pi
    rcases trs_decide w a j with same|diff
    · obtain ⟨b,tb,pb,ab⟩ := step a (incl a (.inr rfl)) (ro_pos_transfer w pj (am_rev same))
      obtain ⟨c,tc,pc,bc,away⟩ := ih sub b tb pb
      have ac : ro_less Q e o a c := bc.elim
        (fun r => ro_lt_rows w ab am_refl r) (ro_trans w ab)
      have jc := ro_lt_rows w ac same am_refl
      have ic : ro_less Q e o i c := ij.elim
        (fun r => ro_lt_rows w jc (am_rev r) am_refl) (fun h => ro_trans w h jc)
      refine ⟨c,tc,pc,.inr ic,?_⟩
      rintro z (hz|rfl)
      · exact away z hz
      exact ro_strict w ac
    refine ⟨j,tj,pj,ij,?_⟩
    rintro z (hz|rfl)
    · exact out z hz
    exact diff
  obtain ⟨y,ty,_,_,out⟩ := all (fun z h => (eq z).mpr h) x start px
  exact ⟨y,ty,fun z h => out z ((eq z).mp h)⟩

/-- Whenever a finite record with the unit receives answers to
    its unit column, some answer is outside all its old rows. The
    answer may be chosen separately for each request. -/
theorem hs_unit_growth (sol : rax_solution Q e K L) {S T : X → Prop}
    (fin : Release.Batch S) (unit : S e)
    (read : ∀ x, S x → ∃ y, K x e y ∧ T y) :
    ∃ x y, S x ∧ K x e y ∧ T y ∧ ∀ z, S z → ¬ SameRow Q z y := by
  obtain ⟨o,_,_,_,_,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  let output (b : X) := ∃ a, S a ∧ K a e b ∧ T b
  have step : ∀ a, S a → ro_positive Q e o a →
      ∃ b, output b ∧ ro_positive Q e o b ∧ ro_less Q e o a b := by
    intro a sa pa
    obtain ⟨b,hit,tb⟩ := read a sa
    exact ⟨b,⟨a,sa,hit,tb⟩,hs_unit_rise w pa ((k a e b).mp hit)⟩
  obtain ⟨a,ta,pa,_⟩ := step e unit (ro_unit w)
  obtain ⟨y,⟨x,sx,hit,ty⟩,out⟩ := hs_unit_escape w fin step ta pa
  exact ⟨x,y,sx,hit,ty,out⟩

/-- On the whole carrier every such request already has an answer.
    There is no finite bound on the rows needed to do this. -/
theorem hs_unit_carrier (sol : rax_solution Q e K L) :
    (∀ x, ∃ y, K x e y) ∧ ¬ Release.Batch (fun _ : X => True) := by
  obtain ⟨_,_,_,_,_,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have all : ∀ x, ∃ y, K x e y := by
    intro x
    obtain ⟨y,hit,_⟩ := (ac_total w x e).1
    exact ⟨y,(k x e y).mpr hit⟩
  refine ⟨all,?_⟩
  intro fin
  have read : ∀ x, True → ∃ y, K x e y ∧ True := by
    intro x _
    obtain ⟨y,hit⟩ := all x
    exact ⟨y,hit,True.intro⟩
  obtain ⟨_,y,_,_,_,out⟩ := hs_unit_growth sol (T := fun _ => True) fin True.intro read
  exact out y True.intro am_refl

#print axioms hs_unit_rise
#print axioms hs_unit_escape
#print axioms hs_unit_growth
#print axioms hs_unit_carrier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
