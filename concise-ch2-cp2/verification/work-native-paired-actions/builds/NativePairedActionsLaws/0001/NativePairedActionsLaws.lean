import NativePairedActionsOperations
import NativePairedActionsRatios

/-! The raw test detects the origin. Inversion reverses every move and gives the unit action in both orders. Both measured outputs exist uniquely. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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

theorem Frame.reciprocal (d : Frame K e f o) (ha : Active (KernelEdges K) e a) :
    ∃ b, Active (KernelEdges K) e b ∧ Reciprocal K e o a b ∧ Reciprocal K e o b a ∧
      (∀ c, Reciprocal K e o a c ∨ Reciprocal K e o c a → c=b) ∧
      (∀ x y, Move K e o a x y ↔ Move K e o b y x) ∧
      Equivalent (Compose (Move K e o b) (Move K e o a)) (Move K e o e) ∧
      Equivalent (Compose (Move K e o a) (Move K e o b)) (Move K e o e) := by
  obtain ⟨b,r,n,h,j,u⟩ := d.spine.two_sided_inverse ha.1 ha.2
  exact ⟨b,⟨r,n⟩,d.apply_iff.mpr h,d.apply_iff.mpr j,
    fun _ g => u _ (g.imp d.apply_iff.mp d.apply_iff.mp),d.undo h,
    d.composition ha h,d.composition ⟨r,n⟩ j⟩

theorem Frame.anisotropy (d : Frame K e f o) (x : X) :
    Test K e o x x o ↔ x=o := by
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have sum := m.plus_zero ro p.origin
  constructor
  · intro h
    obtain ⟨a,b,g⟩ := p.cover x
    obtain ⟨_,i⟩ := adjoint_exists p g.1
    obtain ⟨_,j⟩ := adjoint_exists p g.2.1
    obtain ⟨_,t⟩ := p.product g.1 i.1
    obtain ⟨_,u⟩ := p.product g.2.1 j.1
    obtain ⟨_,s⟩ := m.sum_exists p.origin (product_axis t) (product_axis u)
    have eq := pair_unique p (pair_grid p g g i j t u s) (d.test_iff.mp h)
    obtain ⟨l,r⟩ := anisotropic p i j t u s (eq.symm ▸ p.origin)
    obtain rfl := p.pin l
    obtain rfl := p.pin r
    apply p.pin
    intro y hit
    obtain ⟨_,_,k⟩ := p.cover y
    obtain ⟨_,v⟩ := adjoint_exists p k.1
    obtain ⟨_,w⟩ := adjoint_exists p k.2.1
    have z := pair_grid p g k v w (p.times_zero_left v.1) (p.times_zero_left w.1) sum
    exact p.origin e (p.symmetric ((pair_hit p z).mp hit))
  · rintro rfl
    have j := adjoint_zero p
    have z := p.times_zero_right ro
    exact d.test (pair_grid p (p.row_zero ro) (p.row_zero ro) j j z z sum)

theorem Sound.measurements (d : Sound K e f o) (x y : X) :
    ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ u v, Ratios K e f o x y u v → u=q ∧ v=t := by
  obtain ⟨q,t,g,one⟩ := metric_value d.spine d.anchor x y
  have r := (d.ratios x y q t).mpr g
  refine ⟨_,_,r,?_,fun _ _ h => one _ _ ((d.ratios _ _ _ _).mp h)⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,s⟩ := r
  exact s

#print axioms Frame.reciprocal
#print axioms Frame.anisotropy
#print axioms Sound.measurements
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
