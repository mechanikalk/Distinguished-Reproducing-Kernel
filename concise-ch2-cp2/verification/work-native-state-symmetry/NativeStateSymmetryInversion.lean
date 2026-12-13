import NativeStateSymmetryNegate

/-! A nonidentity involution among the parallel motions fixing the origin forces additive inversion. The test itself mentions only incidences, compositions and row equivalence. -/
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

def Turn (Q D : X → X → Prop) :=
  Generation.Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧
  (∀ x y z, D x y → D y z → SameRow Q x z) ∧
  ¬ (∀ x y, D x y → SameRow Q x y)

def ContactUnit (Q : X → X → Prop) (a : X) :=
  ∃ D b, Turn Q D ∧ D a b ∧ Q a b

variable (p : Spine Q e f o)
include p

theorem parallel_rows (m : Generation.Parallel Q M) (n : Generation.Parallel Q N)
    (mo : M o o) (no : N o o) (ma : M e a) (na : N e a)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  intro y
  obtain ⟨t,rt,h,_⟩ := pair_value p x y
  obtain ⟨_,prod⟩ := p.product (p.parallel_axis m mo (.inl rfl) ma) rt
  exact (pair_hit p (pair_left p m mo ma mx h prod)).trans
    (pair_hit p (pair_left p n no na nx h prod)).symm

theorem turn_value (t : Turn Q D) (da : D e a) : Plus Q e f e a o := by
  obtain ⟨d,⟨z,hz,dz⟩,sq,ne⟩ := t
  have doo : D o o := p.pin hz ▸ dz
  have ra := p.parallel_axis d doo (.inl rfl) da
  obtain ⟨w,dw⟩ := d.total a
  have we : w=e := p.axis (.inl rfl) (fun t => (sq e a w da dw t).symm)
  have aa := p.parallel_product d doo da ra dw
  subst w
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,add⟩ := ops.sum_exists p.origin (.inl rfl) ra
  obtain ⟨c,m⟩ := p.product ra add.1
  have eq := p.incidence.single p.moves (p.left_dist add (p.unit_right ra) aa m)
    (ops.commute p.origin add)
  subst c
  rcases p.split add.1 with h|n
  · exact p.pin h ▸ add
  have ae := p.cancel_right n m (p.unit_left add.1)
  have stay : Generation.Parallel Q Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  exact (ne (fun x _ h => parallel_rows p stay d rfl doo rfl (ae ▸ da) (x:=x) rfl h)).elim

#print axioms Turn
#print axioms ContactUnit
#print axioms parallel_rows
#print axioms turn_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
