import ReturnCompareRadius


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Take the first positive squared radius of a finite batch capped by
    the unit, then halve it. This construction also covers an empty batch. -/
theorem rv_strict_radius (h : rf_law Q e o) (s : Start Q e f o) (batch : Batch U) :
    ∃ m, NormLess Q e o m ∧ NormLess Q e m e ∧
      ∀ x a, U x → Projective.pairing Q e x x a → NormLess Q e o a → NormLess Q e m a := by
  have p := s.1.spine
  let R := fun a => ∃ x, U x ∧ Projective.pairing Q e x x a
  have fin : Batch R := by
    apply lub_rad_send (fun x a => Projective.pairing Q e x x a) batch
    intro x
    obtain ⟨a,_,xx,only⟩ := pair_value p x x
    exact ⟨a,xx,only⟩
  have fixed : ∀ a, R a → Adjoint Q e f a a := by
    rintro _ ⟨_,_,xx⟩
    exact rv_fixed s xx
  have oe := lub_unit_positive s
  obtain ⟨t,tag,ot,low⟩ := lub_avoid_first h s fin fixed (adjoint_zero p) (adjoint_unit p) oe
  have ft : Adjoint Q e f t t := tag.elim (fun eq => eq.symm ▸ adjoint_unit p) (fixed t)
  obtain ⟨m,_,_,om,mt,_⟩ := dy_middle s (adjoint_zero p) ft ot
  exact ⟨m,om,norm_strict_left p s.from_contact mt (low e (.inl rfl) oe),
    fun x a ux xx oa => norm_strict_left p s.from_contact mt (low a (.inr ⟨x,ux,xx⟩) oa)⟩

/-- Any finite collection of positive points admits another positive
    point strictly below each of them in the table comparison. -/
theorem rv_strict_batch (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (batch : Batch U)
    (pos : ∀ x, U x → ¬ Range.Precedes K x o) :
    ∃ z, ¬ Range.Precedes K z o ∧ Range.Precedes K z e ∧
      ∀ x, U x → Range.Precedes K z x ∧ ¬ Range.Precedes K x z := by
  have p := s.1.spine
  have oo := origin_pair p o
  have ee := line_pair p (adjoint_unit p).1 (adjoint_unit p) (p.unit_right (adjoint_unit p).1)
  obtain ⟨m,om,me,below⟩ := rv_strict_radius h s batch
  obtain ⟨z,zz⟩ := rv_realize s (lub_le s om)
  refine ⟨z,fun zo => lub_absurd s om ((rv_le r zz oo).mp zo),
    (rv_le r zz ee).mpr (lub_le s me),?_⟩
  intro x ux
  obtain ⟨a,_,xx,_⟩ := pair_value p x x
  have oa := (lub_cases h s (adjoint_zero p) (rv_fixed s xx)).resolve_right
    (fun ao => pos x ux ((rv_le r xx oo).mpr ao))
  have ma := below x a ux xx oa
  exact ⟨(rv_le r zz xx).mpr (lub_le s ma),fun xz => lub_absurd s ma ((rv_le r xx zz).mp xz)⟩

/-- Every finite batch of the positive unit ball allows a positive
    strict lower bound. The entire ball has no positive lower bound,
    even with all its upper comparisons weakened to allow equality. -/
theorem rv_strict_gap (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    ∃ U : X → Prop, (∀ x, U x → Range.Precedes K x e ∧ ¬ Range.Precedes K x o) ∧
      (∀ V, Batch V → (∀ x, V x → U x) →
        ∃ z, ¬ Range.Precedes K z o ∧ Range.Precedes K z e ∧
          ∀ x, V x → Range.Precedes K z x ∧ ¬ Range.Precedes K x z) ∧
      ¬ ∃ z, ¬ Range.Precedes K z o ∧ ∀ x, U x → Range.Precedes K z x := by
  refine ⟨fun x => Range.Precedes K x e ∧ ¬ Range.Precedes K x o,
    fun _ u => u,fun _ fin sub => rv_strict_batch h s r fin (fun x vx => (sub x vx).2),?_⟩
  rintro ⟨z,pos,lower⟩
  obtain ⟨x,xo,xe,below⟩ := rv_strict_batch h s r (Release.single z)
    (fun _ eq => eq.symm ▸ pos)
  exact (below z rfl).2 (lower x ⟨xe,xo⟩)

#print axioms rv_strict_radius
#print axioms rv_strict_batch
#print axioms rv_strict_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
