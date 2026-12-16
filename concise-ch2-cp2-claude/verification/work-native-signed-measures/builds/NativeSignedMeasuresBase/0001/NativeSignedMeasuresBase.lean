import NativeStateSymmetryDual

/-! The domain is visible from either projection. A reciprocal witnesses a nonzero denominator. -/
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

variable {sign : Bool}

def Determined (Q : X → X → Prop) (e : X) (sign : Bool) (x y : X) :=
  ∃ q t, metric Q e sign x y q t ∧
    (∀ u, quadrance Q e sign x y u ↔ u=q) ∧ (∀ v, spread Q e sign x y v ↔ v=t)

variable (p : Spine Q e f o)
include p

theorem live_factors (h : Projective.times Q e x y z) (nz : ¬ Origin Q z) :
    (¬ Origin Q x) ∧ ¬ Origin Q y := by
  have t := (p.incidence.projective_times p.moves _ _ _).mp h
  obtain ⟨rx,ry⟩ := product_axes t
  constructor
  · intro zero
    obtain rfl := p.pin zero
    exact nz ((p.incidence.rays.single t (p.times_zero_left ry)).symm ▸ p.origin)
  intro zero
  obtain rfl := p.pin zero
  exact nz ((p.incidence.rays.single t (p.times_zero_right rx)).symm ▸ p.origin)

theorem reading_domain (h : metric Q e sign x y q t) : Projective.domain Q e sign x y := by
  obtain ⟨d,r,_,v,_⟩ := h
  exact ⟨d,r,(live_factors p v p.unit).1⟩

theorem determined_iff (a : Anchor Q e) :
    Determined Q e sign x y ↔ Projective.domain Q e sign x y := by
  refine ⟨fun ⟨_,_,h,_⟩ => reading_domain p h,?_⟩
  intro d
  obtain ⟨q,t,r,u⟩ := metric_on_domain p a d
  exact ⟨q,t,r,fun z => ⟨fun ⟨_,h⟩ => (u _ _ h).1,fun w => ⟨t,w.symm ▸ r⟩⟩,
    fun z => ⟨fun ⟨_,h⟩ => (u _ _ h).2,fun w => ⟨q,w.symm ▸ r⟩⟩⟩

theorem projection_domains (a : Anchor Q e) (sign : Bool) (x y : X) :
    ((∃ q, quadrance Q e sign x y q) ↔ Determined Q e sign x y) ∧
    ((∃ t, spread Q e sign x y t) ↔ Determined Q e sign x y) := by
  have result : ∀ {q t}, metric Q e sign x y q t → Determined Q e sign x y :=
    fun h => (determined_iff p a).mpr (reading_domain p h)
  exact ⟨⟨fun ⟨_,_,v⟩ => result v,fun ⟨q,t,v,_⟩ => ⟨q,t,v⟩⟩,
    ⟨fun ⟨_,_,v⟩ => result v,fun ⟨q,t,v,_⟩ => ⟨t,q,v⟩⟩⟩

#print axioms Determined
#print axioms live_factors
#print axioms reading_domain
#print axioms determined_iff
#print axioms projection_domains
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
