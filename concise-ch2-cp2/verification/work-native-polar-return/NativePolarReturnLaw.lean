import NativePolarReturnTwin

/-! Test axial incidence by transporting a comparison through one symmetry and reading the opposite after a parallel motion. The symmetry need not fix the pivot a priori. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def RespondsAt (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ {M : X → X → Prop}, Generation.Parallel Q M → M o o →
    ∀ {t x y z}, M e t → D x y → M y z → (Radial Q e x ∧ Q t x ↔ HalfTurn Q e z)

def PolarReturn (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  Bridge Q Q D ∧ RespondsAt Q e o D

def ReflectsTable (Q : X → X → Prop) (e o : X) := ∃ D, PolarReturn Q e o D

theorem unchanged (Q : X → X → Prop) : Generation.Parallel Q Eq := by
  refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
  rintro _ _ _ _ _ _ rfl rfl
  exact Iff.rfl

theorem responds_unit (r : RespondsAt Q e o D) (v : D x y) :
    Radial Q e x ∧ Q e x ↔ HalfTurn Q e y :=
  r (unchanged Q) rfl rfl v rfl

variable (p : Spine Q e f o)
include p

theorem half_axis (w : HalfTurn Q e x) : Radial Q e x := by
  obtain ⟨m,⟨_,ho,mz⟩,_⟩ := half_turn p
  exact p.parallel_axis m (p.pin ho ▸ mz) (.inl rfl) w

theorem half_plus (rx : Radial Q e x) (v : HalfTurn Q x y) : Plus Q e f x y o := by
  obtain ⟨m,⟨_,ho,mz⟩,_⟩ := half_turn p
  have ry := p.parallel_axis m (p.pin ho ▸ mz) rx v
  exact (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨rx,ry,zero_axis p.origin,(half_iff p _ _).mp v⟩

theorem half_of_sum (v : Plus Q e f x y o) : HalfTurn Q x y :=
  (half_iff p _ _).mpr ((p.incidence.projective_plus p.moves _ _ _).mpr v).2.2.2

theorem half_single (u : HalfTurn Q e x) (v : HalfTurn Q e y) : x=y :=
  (Seed.moves p.incidence p.moves).cancel p.origin
    (half_plus p (.inl rfl) u) (half_plus p (.inl rfl) v)

#print axioms RespondsAt
#print axioms PolarReturn
#print axioms ReflectsTable
#print axioms unchanged
#print axioms responds_unit
#print axioms half_axis
#print axioms half_plus
#print axioms half_of_sum
#print axioms half_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
