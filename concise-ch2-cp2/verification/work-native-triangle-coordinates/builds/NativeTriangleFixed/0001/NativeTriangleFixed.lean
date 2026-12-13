import NativeTriangleFixedOrbit

/-! The points characterized by singleton comparison classes admit closed arithmetic, unique two-sided inverses away from zero and anisotropic sums of two squares. -/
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


structure SoloArithmetic (A : X → X → X → Prop) (Q : X → X → Prop) (e f o : X) : Prop where
  criterion : ∀ x, Solo A Q e o x ↔ Adjoint Q e f x x
  fixed : ∀ x, Solo A Q e o x ↔ ∀ D, Transport A D → D e e → ∀ y, D x y → y=x
  zero : Solo A Q e o o
  one : Solo A Q e o e
  distinct : e≠o
  add : ∀ {x y z}, Solo A Q e o x → Solo A Q e o y → Plus Q e f x y z → Solo A Q e o z
  subtract : ∀ {x y z}, Solo A Q e o x → Solo A Q e o y → Difference Q e f x y z → Solo A Q e o z
  multiply : ∀ {x y z}, Solo A Q e o x → Solo A Q e o y → Times Q e f x y z → Solo A Q e o z
  sum : ∀ {x y}, Solo A Q e o x → Solo A Q e o y →
    ∃ z, Solo A Q e o z ∧ Plus Q e f x y z ∧ ∀ w, Plus Q e f x y w → w=z
  difference : ∀ {x y}, Solo A Q e o x → Solo A Q e o y →
    ∃ z, Solo A Q e o z ∧ Difference Q e f x y z ∧ ∀ w, Difference Q e f x y w → w=z
  product : ∀ {x y}, Solo A Q e o x → Solo A Q e o y →
    ∃ z, Solo A Q e o z ∧ Times Q e f x y z ∧ ∀ w, Times Q e f x y w → w=z
  opposite : ∀ {x}, Solo A Q e o x → ∃ y, Solo A Q e o y ∧ Plus Q e f x y o ∧ Plus Q e f y x o
  inverse : ∀ {x}, Solo A Q e o x → ¬ Origin Q x →
    ∃ y, Solo A Q e o y ∧ ¬ Origin Q y ∧ Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ w, Inverse Q e f x w ∨ Inverse Q e f w x → w=y
  no_inverse : ∀ y, ¬ (Inverse Q e f o y ∨ Inverse Q e f y o)
  anisotropic : ∀ {x y u v}, Solo A Q e o x → Solo A Q e o y →
    Times Q e f x x u → Times Q e f y y v → Plus Q e f u v o → x=o ∧ y=o

theorem solo_arithmetic (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (c : Abelian Q e f) : SoloArithmetic A Q e f o := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have eq := solo_iff h vA c
  have zero := (eq _).mpr (adjoint_zero p)
  have distinct : e≠o := fun k => p.unit (k.symm ▸ p.origin)
  have add {x y z} (l : Solo A Q e o x) (r : Solo A Q e o y) (s : Plus Q e f x y z) :=
    (eq z).mpr (((eq x).mp l).add p ((eq y).mp r) s s)
  have sub {x y z} (l : Solo A Q e o x) (r : Solo A Q e o y) (s : Difference Q e f x y z) :=
    (eq z).mpr (Cartesian.fixed_remainder p ((eq y).mp r) ((eq x).mp l) s)
  have mul {x y z} (l : Solo A Q e o x) (r : Solo A Q e o y) (s : Times Q e f x y z) :=
    (eq z).mpr (((eq x).mp l).product p ((eq y).mp r) s (c s))
  refine ⟨eq,solo_stabilizer h vA c,zero,(eq _).mpr (adjoint_unit p),distinct,
    add,sub,mul,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y l r
    obtain ⟨_,s⟩ := ops.sum_exists p.origin l.1 r.1
    exact ⟨_,add l r s,s,fun _ k => p.incidence.single p.moves k s⟩
  · intro x y l r
    obtain ⟨_,s⟩ := ops.solve p.origin r.1 l.1
    exact ⟨_,sub l r s,s,fun _ k => ops.cancel p.origin k s⟩
  · intro x y l r
    obtain ⟨_,s⟩ := p.product l.1 r.1
    exact ⟨_,mul l r s,s,fun _ k => p.incidence.rays.single k s⟩
  · intro x l
    obtain ⟨_,s⟩ := ops.solve p.origin l.1 (zero_axis p.origin)
    exact ⟨_,sub zero l s,s,ops.commute p.origin s⟩
  · intro x l n
    obtain ⟨y,ry,ny,xy,yx,only⟩ := p.two_sided_inverse l.1 n
    obtain ⟨_,a⟩ := adjoint_exists p ry
    have k := only _ (.inr (((eq x).mp l).inverse p a xy))
    exact ⟨y,(eq y).mpr (k ▸ a),ny,xy,yx,only⟩
  · rintro y (s|s)
    · exact distinct (p.incidence.rays.single s (p.times_zero_left (product_axes s).2))
    exact distinct (p.incidence.rays.single s (p.times_zero_right (product_axes s).1))
  intro x y u v l r xx yy z
  obtain ⟨nx,ny⟩ := anisotropic p ((eq x).mp l) ((eq y).mp r) xx yy z p.origin
  exact ⟨p.pin nx,p.pin ny⟩

#print axioms SoloArithmetic
#print axioms solo_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
