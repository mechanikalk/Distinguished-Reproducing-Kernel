import NativeTransposeRows

/-! The adjoint reverses multiplication. For a cube this only changes parentheses. A common output therefore remains common when both cells are transposed. -/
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


theorem adjoint_cube (p : Spine Q e f o) (h : Adjoint Q e f x y)
    (k : Cube Q e x z) (t : Adjoint Q e f z w) : Cube Q e y w := by
  obtain ⟨_,sq,cu⟩ := k
  have mul := p.incidence.projective_times p.moves
  obtain ⟨a,yy⟩ := p.product h.1 h.1
  obtain ⟨_,ya⟩ := p.product h.1 (product_axis yy)
  have hs := h.product p h ((mul _ _ _).mp sq) yy
  have eq := adjoint_unique p (hs.product p h ((mul _ _ _).mp cu) ya) t
  exact ⟨a,(mul _ _ _).mpr yy,(mul _ _ _).mpr (eq ▸ p.associate yy yy ya)⟩

theorem reverse_compact (p : Spine Q e f o) (k : Dual Q e true x y z)
    (t : Adjoint Q e f z w) : Dual Q e true y x w := by
  obtain ⟨_,g,c⟩ := k
  obtain ⟨_,_,r,_⟩ := form_value p true y x
  exact ⟨_,r,adjoint_cube p (form_hermitian p g r) c t⟩

theorem compact_adjoint (p : Spine Q e f o) (g : Dual Q e true x y z)
    (r : Dual Q e true y x w) : Adjoint Q e f z w := by
  obtain ⟨_,ra,_,only⟩ := compact_value p x y
  obtain ⟨_,j⟩ := adjoint_exists p ((only _ g).symm ▸ ra : Radial Q e z)
  exact compact_single p (reverse_compact p g j) r ▸ j

theorem reverse_shared (p : Spine Q e f o) (g : Dual Q e true x y z)
    (l : Dual Q e true u v z) : ∃ w, Dual Q e true y x w ∧ Dual Q e true v u w := by
  obtain ⟨_,_,r,_⟩ := compact_value p y x
  exact ⟨_,r,reverse_compact p l (compact_adjoint p g r)⟩

theorem reverse_shared_iff (p : Spine Q e f o) (x y u v : X) :
    (∃ z, Dual Q e true x y z ∧ Dual Q e true u v z) ↔
      (∃ w, Dual Q e true y x w ∧ Dual Q e true v u w) :=
  ⟨fun ⟨_,g,l⟩ => reverse_shared p g l,fun ⟨_,g,l⟩ => reverse_shared p g l⟩

#print axioms adjoint_cube
#print axioms reverse_compact
#print axioms compact_adjoint
#print axioms reverse_shared
#print axioms reverse_shared_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
