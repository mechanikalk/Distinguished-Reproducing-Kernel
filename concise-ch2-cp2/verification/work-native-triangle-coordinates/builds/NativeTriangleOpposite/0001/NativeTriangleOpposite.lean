import NativeTriangleMotion

/-! Reversing a column and taking its reciprocal changes the sign. Incidence bridges preserve column reversal, so either signed transport law gives the other. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def FlipLabel (Q : X → X → Prop) (e a b : X) :=
  (Origin Q a ∧ Origin Q b) ∨ Projective.inverse Q e a b

theorem flip_label_cancel (p : Spine Q e f o)
    (l : FlipLabel Q e a x) (r : FlipLabel Q e b x) : a=b := by
  rcases l with h|l
  · rcases r with k|r
    · exact (p.pin h.1).trans (p.pin k.1).symm
    exact ((live_factors p r p.unit).2 h.2).elim
  have nx := (live_factors p l p.unit).2
  have k := r.resolve_left (fun h => nx h.2)
  have mul := p.incidence.projective_times p.moves
  exact p.cancel_right nx ((mul _ _ _).mp l) ((mul _ _ _).mp k)

theorem flip_label_exists (p : Spine Q e f o) (ra : Radial Q e a) :
    ∃ b, FlipLabel Q e a b := by
  rcases p.split ra with z|n
  · exact ⟨a,.inl ⟨z,z⟩⟩
  obtain ⟨_,_,_,inv,_⟩ := p.two_sided_inverse ra n
  exact ⟨_,.inr ((p.incidence.projective_times p.moves _ _ _).mpr inv)⟩

theorem opposite_label (p : Spine Q e f o) (neg : IntrinsicSum Q y v o) (x z : X) :
    Dual Q e false x y z ↔ ∃ a, Dual Q e true x v a ∧ FlipLabel Q e a z := by
  constructor
  · rintro ⟨b,form,t⟩
    obtain ⟨a,cube,inv⟩ := (show ∃ a, Cube Q e b a ∧ FlipLabel Q e a z from t)
    obtain ⟨_,_,g,_⟩ := form_value p true x v
    exact ⟨a,⟨b,(other_shift p neg form g).symm ▸ g,cube⟩,inv⟩
  rintro ⟨a,⟨b,form,cube⟩,inv⟩
  obtain ⟨_,_,g,_⟩ := form_value p false x y
  exact ⟨b,other_shift p neg g form ▸ g,a,cube,inv⟩

theorem compact_label (p : Spine Q e f o) (neg : IntrinsicSum Q y v o) (x a : X) :
    Dual Q e true x v a ↔ ∃ z, Dual Q e false x y z ∧ FlipLabel Q e a z := by
  constructor
  · intro g
    obtain ⟨_,r,_,only⟩ := compact_value p x v
    obtain rfl := only _ g
    obtain ⟨z,inv⟩ := flip_label_exists p r
    exact ⟨z,(opposite_label p neg x z).mpr ⟨_,g,inv⟩,inv⟩
  rintro ⟨z,g,inv⟩
  obtain ⟨_,k,r⟩ := (opposite_label p neg x z).mp g
  exact flip_label_cancel p r inv ▸ k

theorem signed_transport_iff (p : Spine Q e f o) (d : Bridge Q Q D) :
    Transport (Dual Q e false) D ↔ Transport (Dual Q e true) D := by
  constructor
  · intro k
    refine ⟨d.left,d.right,?_⟩
    intro x y u v dx dy a
    obtain ⟨w,s⟩ := (sum_laws p).reversible.onto y o
    obtain ⟨_,dw⟩ := d.left w
    have g := negate_reverse p s
    have r := push_sum d dw dy (p.bridge_pin d) g
    exact (compact_label p g x a).trans ((exists_congr fun _ =>
      and_congr (k.2.2 dx dw _) Iff.rfl).trans (compact_label p r u a).symm)
  intro k
  refine ⟨d.left,d.right,?_⟩
  intro x y u v dx dy z
  obtain ⟨w,s⟩ := (sum_laws p).reversible.onto y o
  obtain ⟨_,dw⟩ := d.left w
  have r := push_sum d dy dw (p.bridge_pin d) s
  exact (opposite_label p s x z).trans ((exists_congr fun _ =>
    and_congr (k.2.2 dx dw _) Iff.rfl).trans (opposite_label p r u z).symm)

theorem opposite_compact (h : FactorGeometry Q e f o) (d : Bridge Q Q D)
    (_r : ∀ {a b}, D a b → Radial Q a b) (k : Transport (Dual Q e false) D) :
    Transport (Dual Q e true) D :=
  (signed_transport_iff h.spine d).mp k

#print axioms FlipLabel
#print axioms flip_label_cancel
#print axioms flip_label_exists
#print axioms opposite_label
#print axioms compact_label
#print axioms signed_transport_iff
#print axioms opposite_compact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
