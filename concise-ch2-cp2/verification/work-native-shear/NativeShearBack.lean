import NativeShearSeed
import NativeShearUndo

/-! Any label conflict at a pair with nonzero generated value propagates back to the original pair. Reverse the path, never dividing by a vanishing factor. -/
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

def DeterminateAt (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) (x y : X) :=
  ∀ {u v}, Radial Q e u → Radial Q e v → A x y u → A x y v → u=v

theorem propagate_scale (p : Spine Q e f o) (rz : Radial Q e z)
    (s : ProjectiveScale Q e a x u) (v : ProjectiveScale Q e a z t) (nt : ¬ Origin Q t)
    {B : X → X → Prop} (h : ¬ Origin Q z →
      ∀ {i j}, Radial Q e i → Radial Q e j → B x i → B x j → i=j)
    (back : ∀ {i j b}, ProjectiveScale Q e b u x → ProjectiveScale Q e b i j → B u i → B x j) :
    ∀ {i j}, Radial Q e i → Radial Q e j → B u i → B u j → i=j := by
  have m := scaled_value p rz v
  have na : ¬ Origin Q a := by
    intro bad
    obtain rfl := p.pin bad
    exact nt ((p.incidence.rays.single m (p.times_zero_left rz)).symm ▸ p.origin)
  have nz : ¬ Origin Q z := by
    intro bad
    obtain rfl := p.pin bad
    exact nt ((p.incidence.rays.single m (p.times_zero_right s.1)).symm ▸ p.origin)
  obtain ⟨b,rb,nb,r⟩ := undo_scale p s na
  intro i j ri rj left right
  obtain ⟨_,bi⟩ := scale_full p rb i
  obtain ⟨_,bj⟩ := scale_full p rb j
  have pi := scaled_value p ri bi
  have pj := scaled_value p rj bj
  obtain rfl := h nz (product_axis pi) (product_axis pj) (back r bi left) (back r bj right)
  exact cancel_factor p.incidence.rays nb pi pj

theorem propagate (p : Spine Q e f o) (s : StablePair Q e f A)
    (atSeed : DeterminateAt Q e A e f) (g : GeneratedPair Q e f x y z) (nz : ¬ Origin Q z) :
    DeterminateAt Q e A x y := by
  let B := fun u v w => Radial Q e w ∧ (¬ Origin Q w → DeterminateAt Q e A u v)
  suffices h : StablePair Q e f B from fun _ _ r t => (g B h).2 nz r t
  refine ⟨⟨.inl rfl,fun _ => atSeed⟩,?_,?_,?_,?_⟩
  · intro x y z a u t m k l
    exact ⟨product_axis (scaled_value p m.1 l),fun nt =>
      propagate_scale p m.1 k l nt (B:=fun i j => A i y j) (m.2 ·)
        (fun r b d => s.first d r b)⟩
  · intro x y z a v t m k l
    exact ⟨product_axis (scaled_value p m.1 l),fun nt =>
      propagate_scale p m.1 k l nt (B:=A x) (m.2 ·)
        (fun r b d => s.second d r b)⟩
  · intro x y z u m k
    exact ⟨m.1,fun n _ _ r t a b =>
      m.2 n r t (s.left a (column_reverse p k)) (s.left b (column_reverse p k))⟩
  intro x y z v m k
  exact ⟨m.1,fun n _ _ r t a b =>
    m.2 n r t (s.right a (column_reverse p k)) (s.right b (column_reverse p k))⟩

#print axioms DeterminateAt
#print axioms propagate_scale
#print axioms propagate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
