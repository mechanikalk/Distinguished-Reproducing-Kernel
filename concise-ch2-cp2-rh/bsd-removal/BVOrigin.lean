import BVRealize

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- If every marked position were blank, no independent choice
    could have been made. -/
theorem bv_origin (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (na : ¬ SameRow Q A o)
    (pick : BVPick Q e o A o s C F) (only : ∀ a b, F a b → SameRow Q a o) :
    (∀ x, ¬ C x) ∧ ∀ a b, ¬ F a b := by
  refine pick (fun _ H G => (∀ a b, G a b → SameRow Q a o) →
    (∀ x, ¬ H x) ∧ ∀ a b, ¬ G a b) ?_ ?_ only
  · exact fun _ _ _ => ⟨fun _ h => h,fun _ _ h => h⟩
  intro i j H G x y ih _ _ free all
  have old := (ih (fun a b hit => all a b (.inl hit))).1
  have xo := all x y (.inr ⟨am_refl,am_refl⟩)
  obtain ⟨z,xz,_,no⟩ := free.2 x bu_seed free.1
  have span : BUSpan Q e o A o (fun _ => False) o z :=
    fun I ok _ hit => xz I ok (fun a ha => (old a ha).elim) (ok.2.1 o x hit (am_rev xo))
  have zo := ((bu_torsion w hA na).2.1 z).mp span
  exact (no (fun _ ok _ hit => ok.2.1 z x hit (am_trans zo (am_rev xo)))).elim

def BVOne (Q : X → X → Prop) (o : X) : X → X → Prop :=
  BVInsert Q (fun _ _ => False) o o

/-- A point that contributes no independent direction still fits
    precisely one divisor pass. This concerns this specific mark only. -/
def BVExample (Q : X → X → Prop) (e o A : X) : Prop :=
  BVList Q e o A o e (BVOne Q o) ∧
  (∀ s C, ¬ BVPick Q e o A o s C (BVOne Q o)) ∧
  (∃ h G, BUMask Q e o A o h ∧ ¬ SameRow Q h o ∧
    BORepeat Q e o (BUCoeff Q e o A o h) e G ∧ BVFit Q e o A o (BVOne Q o) G) ∧
  ∀ h j G, BUMask Q e o A o h → BORepeat Q e o (BUCoeff Q e o A o h) j G →
    (BVFit Q e o A o (BVOne Q o) G ↔ SameRow Q e j)

theorem bv_example (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (na : ¬ SameRow Q A o) : BVExample Q e o A := by
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have list : BVList Q e o A o e (BVOne Q o) :=
    bv_insert (bv_empty am_refl) oe (bu_origin w hA) (fun _ _ h => h.elim)
  obtain ⟨h,mask,nh⟩ := (bu_example w hA na).1
  obtain ⟨G,path⟩ := (bu_reading w hA zero mask).2.2.1 e (count_one w)
  refine ⟨list,?_,⟨h,G,mask,nh,path,(bv_fit w hA zero mask nh list path).mpr am_refl⟩,
    fun _ _ _ test => bv_fit w hA zero test (bu_regular w na test) list⟩
  intro s C pick
  have none := (bv_origin w hA na pick
    (fun _ _ hit => (hit.resolve_left (fun h => h)).1)).2
  exact none o o (.inr ⟨am_refl,am_refl⟩)

#print axioms bv_origin
#print axioms BVOne
#print axioms BVExample
#print axioms bv_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
