import NativeSignedMeasuresDual

/-! A bridge fixing the unit preserves the order of factors. An axial
adjoint reverses their order. Agreement forces commutation, and then
coordinatewise adjoints preserve incidence on the whole plane. -/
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


def MirrorsAxis (Q : X → X → Prop) (e f : X) (D : X → X → Prop) :=
  ∀ {x y}, Radial Q e x → D x y → Adjoint Q e f x y

theorem mirror_comm (p : Spine Q e f o) (d : Bridge Q Q D)
    (h : MirrorsAxis Q e f D) : Commute Q := by
  obtain ⟨_,da⟩ := d.left e
  have de : D e e := adjoint_unique p (h (.inl rfl) da) (adjoint_unit p) ▸ da
  apply (commute_abelian p).mpr
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  obtain ⟨_,dz⟩ := d.left z
  have j := h rx dx
  have k := h ry dy
  obtain ⟨_,vu⟩ := p.product k.1 j.1
  have eq := adjoint_unique p (j.product p k xy vu) (h (product_axis xy) dz)
  have mul := p.incidence.projective_times p.moves
  exact (mul _ _ _).mp ((carry_times p p d de dy dx dz).mpr ((mul _ _ _).mpr (eq ▸ vu)))

theorem twin_bridge (p : Spine Q e f o) (c : Commute Q) : Bridge Q Q (Twin Q e f) :=
  ⟨twin_total p,fun y => (twin_total p y).imp fun _ h => h.reverse p,
    fun u v => u.respects p ((commute_abelian p).mp c) v⟩

theorem mirror_iff (p : Spine Q e f o) :
    Commute Q ↔ ∃ D, Bridge Q Q D ∧ MirrorsAxis Q e f D :=
  ⟨fun c => ⟨_,twin_bridge p c,fun r t => t.axis p r⟩,
    fun ⟨_,d,h⟩ => mirror_comm p d h⟩

theorem twin_iff (p : Spine Q e f o) :
    Commute Q ↔ ∀ x y u v, Twin Q e f x u → Twin Q e f y v → Q x y → Q u v := by
  refine ⟨fun c _ _ _ _ h k => ((twin_bridge p c).edge h k).mp,?_⟩
  intro test
  have d : Bridge Q Q (Twin Q e f) :=
    ⟨twin_total p,fun y => (twin_total p y).imp fun _ h => h.reverse p,
      fun h k => ⟨test _ _ _ _ h k,test _ _ _ _ (h.reverse p) (k.reverse p)⟩⟩
  exact mirror_comm p d (fun r t => t.axis p r)

#print axioms MirrorsAxis
#print axioms mirror_comm
#print axioms twin_bridge
#print axioms mirror_iff
#print axioms twin_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
