import NativeWholeBook

/-! A single unit ray detects reversal of the order of factors through probe replies alone. The incidence correspondence can be constructed on all points by the twin relation. -/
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

def UnitReversal (Q : X → X → Prop) (e : X) :=
  ∃ D, Bridge Q Q D ∧ D e e ∧
    ∀ x y, Radial Q e x → D x y → SameProbes Q e x y e

theorem probe_adjoint_iff (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y) :
    SameProbes Q e x y e ↔ Adjoint Q e f x y := by
  obtain ⟨_,j⟩ := adjoint_exists p rx
  have h := probe_equal p (line_pair p (.inl rfl) j (p.unit_left j.1)) (p.unit_pair ry)
  exact h.trans ⟨fun eq => eq ▸ j,fun k => adjoint_unique p j k⟩

theorem unit_probe_action (p : Spine Q e f o) (d : Bridge Q Q D) (de : D e e) :
    (∀ x y, Radial Q e x → D x y → SameProbes Q e x y e) ↔ MirrorsAxis Q e f D :=
  ⟨fun h {_ _} rx dx => (probe_adjoint_iff p rx (push_radial p d de dx rx)).mp
    (h _ _ rx dx),
   fun m _ _ rx dx => (probe_adjoint_iff p rx (push_radial p d de dx rx)).mpr (m rx dx)⟩

theorem twin_unit_probes (p : Spine Q e f o) (c : Abelian Q e f) :
    Bridge Q Q (Twin Q e f) ∧ Twin Q e f e e ∧ Twin Q e f f f ∧
      ∀ x y, Radial Q e x → Twin Q e f x y → SameProbes Q e x y e := by
  have d := twin_bridge p ((commute_abelian p).mpr c)
  have tf : Twin Q e f f f := (north p).matchPoint
  exact ⟨d,twin_pivot p,tf,(unit_probe_action p d (twin_pivot p)).mpr
    (fun rx dx => dx.axis p rx)⟩

theorem unit_reversal_iff (p : Spine Q e f o) : UnitReversal Q e ↔ Abelian Q e f := by
  constructor
  · rintro ⟨D,d,de,h⟩
    exact (commute_abelian p).mp (mirror_comm p d ((unit_probe_action p d de).mp h))
  intro c
  obtain ⟨d,de,_,h⟩ := twin_unit_probes p c
  exact ⟨_,d,de,h⟩

#print axioms UnitReversal
#print axioms probe_adjoint_iff
#print axioms unit_probe_action
#print axioms twin_unit_probes
#print axioms unit_reversal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
