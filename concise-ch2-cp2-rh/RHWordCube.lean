import RHNormalizedWord
import RHNodes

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
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

theorem cube_input (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a r) : Aligned Q e a ∧ Aligned Q e r := by
  obtain ⟨_,aa,at'⟩ := h
  exact ⟨ad_axis w aa,am_closed w at' (am_closed w aa (ad_axis w aa))⟩

theorem cube_positive (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a r) (pa : ro_positive Q e o a) : ro_positive Q e o r := by
  have nr := fun z => pa.2 ((hs_cube_zero w h).mp z)
  obtain ⟨_,aa,at'⟩ := h
  exact ⟨ro_product w pa.1 (ro_product w pa.1 pa.1 aa) at',nr⟩

theorem word_cube (w : rw_marked Q e o f M D P)
    (path : EdgeWord Q e o α β F) {Y : ι → X} {Z' : ι → ι → X}
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (h : F (fun i j => hs_pair Q e o true e (Y i) e (Z' i j)) x) :
    ∃ y, F (fun i j => K (Y i) (Z' i j)) y ∧ hs_cube Q e o x y := by
  refine word_map (U:=fun i j => hs_pair Q e o true e (Y i) e (Z' i j))
    (V:=fun i j => K (Y i) (Z' i j)) path (fun _ _ => hs_cube Q e o) ?_ ?_ h
  · intro i j a ha
    obtain ⟨b,ab,_⟩ := denominator_cube w (hs_axis w ha)
    exact ⟨b,(k' _ _ _).mpr ((hs_compact w).mpr ⟨a,ha,ab⟩),ab⟩
  intro _ _ _ a b c d u ab cd ac
  obtain ⟨v,bd,_⟩ := am_total w (cube_input w ab).2 d
  exact ⟨v,bd,hs_cube_product w ab cd ac bd⟩

/-- At ball points every reciprocal in the word is a genuine inverse. -/
theorem word_inverse_cube (w : rw_marked Q e o f M D P)
    (path : EdgeWord Q e o α β F) {Y : ι → X} {Z' : ι → ι → X}
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ball : ∀ i, rball Q e o (Y i)) (ball' : ∀ i j, rball Q e o (Z' i j))
    (h : F (fun i j => hs_pair Q e o false e (Y i) e (Z' i j)) x) :
    ∃ y, F (fun i j => L (Y i) (Z' i j)) y ∧ ∃ t, hs_cube Q e o x t ∧ am_mul Q e o t y e := by
  refine word_map (U:=fun i j => hs_pair Q e o false e (Y i) e (Z' i j))
    (V:=fun i j => L (Y i) (Z' i j)) path
    (fun _ _ a b => ∃ t, hs_cube Q e o a t ∧ am_mul Q e o t b e) ?_ ?_ h
  · intro i j a ha
    obtain ⟨t,cube,rt⟩ := denominator_cube w (hs_axis w ha)
    have na : ¬ SameRow Q a o := fun z => rball_avoid w (ball i) (ball' i j)
      ((hs_boundary w).mp ((hs_zero w ha).mp z))
    obtain ⟨b,_,_,_,tb,_⟩ := am_inverse w rt (fun z => na ((hs_cube_zero w cube).mp z))
    exact ⟨b,(l' _ _ _).mpr ((hs_partner w).mpr ⟨a,t,ha,cube,.inr tb⟩),t,cube,tb⟩
  rintro _ _ _ a b c d u ⟨m,ma,mb⟩ ⟨n,nc,nd⟩ ac
  obtain ⟨t,mn,_⟩ := am_total w (ad_axis w mb) n
  obtain ⟨v,bd,_⟩ := am_total w (ad_axis w (am_reverse w mb)) d
  exact ⟨v,bd,t,hs_cube_product w ma nc ac mn,aq_quad w mb nd mn bd am_one_left⟩

theorem cube_same (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a x) (g : hs_cube Q e o a y) : SameRow Q x y := by
  obtain ⟨_,aa,ax⟩ := h
  obtain ⟨_,bb,by'⟩ := g
  exact am_congr w ax by' am_refl (am_congr w aa bb am_refl am_refl)

#print axioms cube_input
#print axioms cube_positive
#print axioms word_cube
#print axioms word_inverse_cube
#print axioms cube_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
