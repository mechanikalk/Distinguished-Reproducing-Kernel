import NativeContactSample

/-! A single incident pair picks out the contact label without naming either endpoint or choosing the projection. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Cut (A : X → X → X → Prop) (r s x y : X) := ∃ u, A r s u ∧ A x y u

def CutUnit (A : X → X → X → Prop) (r s a : X) :=
  (A r r a ∨ A r s a) ∧ ¬ Origin (Cut A r s) a

def CutZero (A : X → X → X → Prop) (r s a : X) :=
  (A r r a ∨ A r s a) ∧ Origin (Cut A r s) a

theorem measurement_values (h : FactorGeometry Q e f o) {A : X → X → X → Prop}
    {q t : X} (m : RowMeasure Q e f o x y q t) :
    (Agree A (RowQuadrance Q e f o) → ∀ a, A x y a ↔ a=q) ∧
    (Agree A (RowSpread Q e f o) → ∀ a, A x y a ↔ a=t) := by
  obtain ⟨_,_,_,_,u⟩ := h.arithmetic.values x y
  obtain ⟨rfl,rfl⟩ := u _ _ m
  exact ⟨fun k _ => ⟨fun l => let ⟨_,b⟩ := (k _ _ _).mp l; (u _ _ b).1,
    fun eq => eq.symm ▸ (k _ _ _).mpr ⟨_,m⟩⟩,
    fun k _ => ⟨fun l => let ⟨_,b⟩ := (k _ _ _).mp l; (u _ _ b).2,
    fun eq => eq.symm ▸ (k _ _ _).mpr ⟨_,m⟩⟩⟩

theorem contact_cut (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) (c : Q r s) :
    Equivalent (Cut A r s) Q := by
  have u := measurement_values (A:=A) h (endpoint_contact h c)
  intro x y
  rcases v with l|l
  · refine Iff.trans ?_ (endpoint_quadrance h)
    exact ⟨fun ⟨_,a,b⟩ => (l x y e).mp ((u.1 l _).mp a ▸ b),
      fun k => ⟨e,(u.1 l _).mpr rfl,(l _ _ _).mpr k⟩⟩
  refine Iff.trans ?_ (endpoint_spread h)
  exact ⟨fun ⟨_,a,b⟩ => (l x y o).mp ((u.2 l _).mp a ▸ b),
    fun k => ⟨o,(u.2 l _).mpr rfl,(l _ _ _).mpr k⟩⟩

theorem cut_labels (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) (c : Q r s) (a : X) :
    (A r r a ∨ A r s a) ↔ a=o ∨ a=e := by
  have d := measurement_values (A:=A) h (endpoint_diagonal h r)
  have k := measurement_values (A:=A) h (endpoint_contact h c)
  rcases v with l|l
  · exact or_congr (d.1 l a) (k.1 l a)
  exact (or_congr (d.2 l a) (k.2 l a)).trans ⟨Or.symm,Or.symm⟩

theorem cut_marks (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) (c : Q r s) (a : X) :
    (CutUnit A r s a ↔ a=e) ∧ (CutZero A r s a ↔ a=o) := by
  have l := cut_labels h v c
  have d := contact_cut h v c
  have n : ¬ Origin (Cut A r s) e := fun k => h.spine.unit ((d.origin e).mp k)
  have z := (d.origin o).mpr h.spine.origin
  exact ⟨⟨fun t => ((l _).mp t.1).resolve_left (fun eq => t.2 (eq.symm ▸ z)),
      fun eq => ⟨(l _).mpr (.inr eq),eq.symm ▸ n⟩⟩,
    ⟨fun t => ((l _).mp t.1).resolve_right (fun eq => n (eq ▸ t.2)),
      fun eq => ⟨(l _).mpr (.inl eq),eq.symm ▸ z⟩⟩⟩

#print axioms Cut
#print axioms CutUnit
#print axioms CutZero
#print axioms measurement_values
#print axioms contact_cut
#print axioms cut_labels
#print axioms cut_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
