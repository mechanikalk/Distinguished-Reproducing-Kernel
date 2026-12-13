import NativePolarReturnLaw

/-! A contact uses the coordinatewise adjoint. A loop requires an additional half-turn. -/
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


theorem twin_reading (p : Spine Q e f o) (m : Generation.Parallel Q M) (mo : M o o)
    (mt : M e t) (d : Twin Q e f x y) (mz : M y z) :
    Radial Q e x ∧ Q t x ↔ Radial Q e z ∧ Q e z := by
  constructor
  · rintro ⟨rx,hit⟩
    have adj := d.axis p rx
    have mul := p.parallel_product m mo mt adj.1 mz
    exact ⟨product_axis mul,((adj.reverse p).at_unit p mul).mp (p.symmetric hit)⟩
  · rintro ⟨rz,hit⟩
    have ry := p.parallel_axis (parallel_reverse m) mo rz mz
    have adj := (d.reverse p).axis p ry
    exact ⟨adj.1,p.symmetric ((adj.at_unit p (p.parallel_product m mo mt ry mz)).mpr hit)⟩

theorem twin_contact (p : Spine Q e f o) (v : ContactUnit Q e) :
    RespondsAt Q e o (Twin Q e f) := by
  intro M m mo t x y z mt d mz
  have a := axial_normal p (.inl rfl) ((contact_iff p).mp v)
  refine (twin_reading p m mo mt d mz).trans ⟨?_,?_⟩
  · rintro ⟨rz,hit⟩
    obtain ⟨_,ho,op⟩ := (anchor_edge p.incidence p.moves a rz).mp hit
    exact half_of_sum p (p.pin ho ▸ op)
  · intro h
    have rz := half_axis p h
    exact ⟨rz,(anchor_edge p.incidence p.moves a rz).mpr
      ⟨o,p.origin,half_plus p (.inl rfl) h⟩⟩

theorem twin_loop (p : Spine Q e f o) (v : Q e e) :
    RespondsAt Q e o (Chain (Twin Q e f) (fun x y => IntrinsicSum Q x y o)) := by
  rintro M m mo t x y z mt ⟨j,d,s⟩ mz
  obtain ⟨w,mw⟩ := m.total j
  have neg : IntrinsicSum Q w z o := p.parallel_pull (parallel_reverse m) mo mw mz mo s
  refine (twin_reading p m mo mt d mw).trans ⟨?_,?_⟩
  · rintro ⟨rw,hit⟩
    obtain rfl := p.incidence.concurrent v hit rw
    exact (half_iff p _ _).mpr neg
  · intro h
    have eq := p.axis (.inl rfl) ((negate_square p w e).mp
      ⟨z,neg,negate_reverse p ((half_iff p _ _).mp h)⟩)
    exact eq.symm ▸ (show Radial Q e e ∧ Q e e from ⟨.inl rfl,v⟩)

theorem construct_return (p : Spine Q e f o) (c : Commute Q) (v : ContactUnit Q e ∨ Q e e) :
    ReflectsTable Q e o := by
  have d := twin_bridge p c
  rcases v with h|h
  · exact ⟨_,d,twin_contact p h⟩
  · exact ⟨_,compose_bridge d (negate_bridge p),twin_loop p h⟩

#print axioms twin_reading
#print axioms twin_contact
#print axioms twin_loop
#print axioms construct_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
