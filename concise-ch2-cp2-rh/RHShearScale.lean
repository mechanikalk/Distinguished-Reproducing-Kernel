import RHShearSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Row equality suffices to cancel a proposed multiplier, even
    when the names on this direction are not unique. -/
theorem shear_cancel (w : rw_marked Q e o f M D P)
    (stable : ∀ x y t z, K x y t → SameRow Q t z → K x y z)
    (unit : ∀ t, K o o t → K o o e) (read : L o o e)
    (only : ∀ t, L o o t → SameRow Q t e) :
    (∀ x y z, hs_rescale Q e o c K x y z ↔ L x y z) ↔
      SameRow Q c e ∧ ∀ x y z, K x y z ↔ L x y z := by
  have id (ce : SameRow Q c e) (x y z : X) :
      hs_rescale Q e o c K x y z ↔ K x y z := by
    constructor
    · rintro ⟨t,kt,m⟩
      exact stable x y t z kt (am_congr w am_one_left m (am_rev ce) am_refl)
    intro kz
    exact ⟨z,kz,am_move w am_one_left (am_rev ce) am_refl am_refl⟩
  constructor
  · intro same
    obtain ⟨t,kt,m⟩ := (same o o e).mpr read
    have ce := only c ((same o o c).mp ⟨e,unit t kt,hs_exact_factor m⟩)
    exact ⟨ce,fun x y z => (id ce x y z).symm.trans (same x y z)⟩
  rintro ⟨ce,same⟩
  exact fun x y z => (id ce x y z).trans (same x y z)

/-- For every admissible mark, both scales and both powers are
    forced as rows. No distinctness of axial names is needed. -/
theorem shear_parameters (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) (u v i j : X) :
    Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
    SameRow Q u e ∧ SameRow Q v e ∧ SameRow Q i c ∧ SameRow Q j c := by
  have blank := ap_zero w o
  have one := ac_unit w blank
  have stableK : ∀ x y t z, rgc_eval Q e o i x y t → SameRow Q t z → rgc_eval Q e o i x y z := by
    rintro x y t z ⟨r,d,xr,rd,p⟩ tz
    exact ⟨r,d,xr,rd,rpow_move w p am_refl am_refl tz⟩
  have stableL : ∀ x y t z, rgc_partner Q e o j x y t → SameRow Q t z →
      rgc_partner Q e o j x y z := by
    rintro x y t z ⟨a,b,d,g,h,k,l,p,m⟩ tz
    refine ⟨a,b,d,g,h,k,l,p,?_⟩
    rcases m with ⟨s,to'⟩|mul
    · exact .inl ⟨s,am_trans (am_rev tz) to'⟩
    exact .inr (am_move w mul am_refl tz am_refl)
  have unitK : ∀ t, rgc_eval Q e o i o o t → rgc_eval Q e o i o o e := by
    rintro t ⟨_,_,_,_,p⟩
    exact (rgc_unit w (rpow_count p) blank).1
  have unitL : ∀ t, rgc_partner Q e o j o o t → rgc_partner Q e o j o o e := by
    rintro t ⟨_,_,_,_,_,_,_,p,_⟩
    exact (rgc_unit w (rpow_count p) blank).2
  have left := shear_cancel (c := u) w stableK unitK one.1
    (fun _ h => ac_compact_unique w h one.1)
  have right := shear_cancel (c := v) w stableL unitL one.2
    (fun _ h => ac_partner_unique w h one.2)
  have eq : ((∀ x y z, rgc_eval Q e o i x y z ↔ ac_compact Q e o x y z) ∧
      (∀ x y z, rgc_partner Q e o j x y z ↔ ac_partner Q e o x y z)) ↔
      rd_terminal Q e o i ∧ rd_terminal Q e o j :=
    (rax_formula w).symm.trans (rax_degree w)
  have first := rd_terminal_iff (a := i) w ee be
  have second := rd_terminal_iff (a := j) w ee be
  apply ((rax_literal w).trans (rax_formula w)).trans
  constructor
  · rintro ⟨k,l⟩
    obtain ⟨ue,a⟩ := left.mp k
    obtain ⟨ve,b⟩ := right.mp l
    obtain ⟨p,q⟩ := eq.mp ⟨a,b⟩
    exact ⟨ue,ve,first.mp p,second.mp q⟩
  rintro ⟨ue,ve,p,q⟩
  obtain ⟨a,b⟩ := eq.mpr ⟨first.mpr p,second.mpr q⟩
  exact ⟨left.mpr ⟨ue,a⟩,right.mpr ⟨ve,b⟩⟩

#print axioms shear_cancel
#print axioms shear_parameters
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
