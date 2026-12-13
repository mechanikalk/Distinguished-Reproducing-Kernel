import NativeTransposeCubes
import NativeTransposeLinear
import NativeTransposeRows

/-! Read just the pivot row against a column through its image. A shared label for each axial input suffices. The image of the pivot may lie anywhere. -/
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

def SharesRow (K : X → X → X → Prop) (Q D : X → X → Prop) (e g : X) :=
  ∀ x u, Radial Q e x → D x u → ∃ z, K e x z ∧ K u g z

variable (p : Spine Q e f o)
include p

theorem extract_cube (pair : Projective.pairing Q e x y a)
    (s : Plus Q e f a e b) (v : Dual Q e true x y z) : Cube Q e b z := by
  obtain ⟨_,_,_,only⟩ := form_value p true x y
  obtain ⟨_,k,t⟩ := v
  have h : Projective.form Q e true x y b := ⟨a,pair,(p.incidence.projective_plus p.moves _ _ _).mpr
    ((Seed.moves p.incidence p.moves).commute p.origin s)⟩
  exact ((only _ k).trans (only _ h).symm) ▸ t

theorem shared_cubes (h : SharesRow (Dual Q e true) Q D e g)
    (dx : D x u) (j : Adjoint Q e f x a) (k : Projective.pairing Q e u g b)
    (l : Plus Q e f a e i) (r : Plus Q e f b e w) : CubeMatch Q e i w := by
  obtain ⟨z,s,t⟩ := h _ _ j.radial dx
  exact ⟨z,extract_cube p (line_pair p (.inl rfl) j (p.unit_left j.1)) l s,extract_cube p k r t⟩

theorem step_pair (d : Bridge Q Q D) (de : D e g) (gg : Projective.pairing Q e g g e)
    (dx : D x u) (j : Adjoint Q e f x a) (k : Projective.pairing Q e u g b)
    (l : Plus Q e f a e i) (r : Plus Q e f b e w) :
    ∃ y v, D y v ∧ Adjoint Q e f y i ∧ Projective.pairing Q e v g w := by
  obtain ⟨y,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin j.radial (.inl rfl)
  obtain ⟨v,dy⟩ := d.left y
  have add := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.2.2
  exact ⟨_,_,dy,j.add p (adjoint_unit p) s l,add_first p (push_sum d dx de dy add) k gg r⟩

theorem shared_adjoint (anc : Anchor Q e) (d : Bridge Q Q D) (de : D e g)
    (h : SharesRow (Dual Q e true) Q D e g) (rx : Radial Q e x)
    (dx : D x u) (k : Projective.pairing Q e u g b) : Adjoint Q e f x b := by
  obtain ⟨a,j⟩ := adjoint_exists p rx
  have gg := image_norm p anc d de
  have succ {z : X} (r : Radial Q e z) :=
    (Seed.moves p.incidence p.moves).sum_exists p.origin r (.inl rfl)
  obtain ⟨_,l⟩ := succ j.1
  obtain ⟨_,r⟩ := succ k.1
  obtain ⟨_,_,dy,j',k'⟩ := step_pair p d de gg dx j k l r
  obtain ⟨_,l'⟩ := succ l.1
  obtain ⟨_,r'⟩ := succ r.1
  obtain ⟨_,_,dz,j'',k''⟩ := step_pair p d de gg dy j' k' l' r'
  obtain ⟨_,l''⟩ := succ l'.1
  obtain ⟨_,r''⟩ := succ r'.1
  have eq := three_cubes p anc l' r' l'' r'' (shared_cubes p h dx j k l r)
    (shared_cubes p h dy j' k' l' r') (shared_cubes p h dz j'' k'' l'' r'')
  have m := Seed.moves p.incidence p.moves
  exact m.cancel p.origin (eq ▸ m.commute p.origin l) (m.commute p.origin r) ▸ j

#print axioms SharesRow
#print axioms extract_cube
#print axioms shared_cubes
#print axioms step_pair
#print axioms shared_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
