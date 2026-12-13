import NativeTriangleThird

/-! The commutator of two skew scalars is skew. For a skew unit i it also anticommutes with i, so both readings of its two antipodes coincide. -/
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


def SeparateOpposites (A : X → X → X → Prop) (Q : X → X → Prop) (e i : X) :=
  ∀ {x y}, Radial Q e x → Radial Q e y → HalfTurn Q x y →
    (∃ z, A x e z ∧ A y e z) → (∃ z, A x i z ∧ A y i z) → x=y

theorem blind_flip (p : Spine Q e f o) (xy : Plus Q e f x y o) (uv : Plus Q e f u v o)
    (xu : Times Q e f x u z) : Times Q e f y v z := by
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have ry := ((add _ _ _).mpr xy).2.1
  have rv := ((add _ _ _).mpr uv).2.1
  have rx := (product_axes xu).1
  obtain ⟨_,xv⟩ := p.product rx rv
  obtain ⟨_,yv⟩ := p.product ry rv
  have sx := p.left_dist uv xu xv (p.times_zero_right rx)
  have sv := p.right_dist xy xv yv (p.times_zero_left rv)
  exact ops.cancel p.origin sv (ops.commute p.origin sx) ▸ yv

theorem blind_skew (p : Spine Q e f o) (ab : Adjoint Q e f a b) (bw : Plus Q e f b w a) :
    ∃ k, Adjoint Q e f w k ∧ Plus Q e f w k o := by
  have ops := Seed.moves p.incidence p.moves
  have rw := ((p.incidence.projective_plus p.moves _ _ _).mpr bw).2.1
  obtain ⟨_,wk⟩ := adjoint_exists p rw
  obtain ⟨_,ak⟩ := ops.sum_exists p.origin ab.radial wk.1
  obtain rfl := adjoint_unique p ((ab.reverse p).add p wk bw ak) ab
  obtain ⟨_,s⟩ := ops.sum_exists p.origin rw wk.1
  exact ⟨_,wk,ops.cancel p.origin (add_chain p bw s ak) (ops.plus_zero ab.1 p.origin) ▸ s⟩

theorem blind_anticommute (p : Spine Q e f o) (ij : Times Q e f i j e)
    (neg : Plus Q e f i j o) (ix : Times Q e f i x a) (xi : Times Q e f x i b)
    (bw : Plus Q e f b w a) (wi : Times Q e f w i u) (iw : Times Q e f i w v) :
    Plus Q e f u v o := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨ri,rx⟩ := product_axes ix
  obtain ⟨_,ii⟩ := p.product ri ri
  have negOne := p.left_dist neg ii ij (p.times_zero_right ri)
  obtain ⟨_,l⟩ := p.product (product_axis ii) rx
  obtain ⟨_,r⟩ := p.product rx (product_axis ii)
  obtain rfl := ops.cancel p.origin
    (ops.commute p.origin (p.right_dist negOne l (p.unit_left rx) (p.times_zero_left rx)))
    (ops.commute p.origin (p.left_dist negOne r (p.unit_right rx) (p.times_zero_right rx)))
  have ia := commute_reassociate p ii ix l
  have bi := p.associate xi ii r
  obtain ⟨_,ib⟩ := p.product ri (product_axis xi)
  have ai := p.associate ix xi ib
  have fwd := p.right_dist bw bi wi ai
  have rev := p.left_dist bw ib iw ia
  obtain ⟨_,s⟩ := ops.sum_exists p.origin (product_axis wi) (product_axis iw)
  exact ops.cancel p.origin (add_chain p fwd s rev) (ops.plus_zero (product_axis bi) p.origin) ▸ s

theorem blind_zero (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) (neg : Plus Q e f i j o)
    (sep : SeparateOpposites A Q e i) (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o)
    (xi : Times Q e f x i u) (ix : Times Q e f i x v) (zero : Plus Q e f u v o) :
    x=o := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,m⟩ := p.product ax.radial ax.1
  have yx := ops.commute p.origin xy
  have n := blind_flip p xy yx m
  have eMark := (marks_coefficients h vA ax (ax.reverse p) m n xy yx).mpr rfl
  obtain ⟨_,xj⟩ := p.product ax.radial ai.1
  obtain rfl := ops.cancel p.origin (p.left_dist neg xi xj (p.times_zero_right ax.radial)) zero
  obtain ⟨_,iy⟩ := p.product ai.radial ax.1
  have sum := p.left_dist xy ix iy (p.times_zero_right ai.radial)
  have iMark := (third_reading h vA ai ij ax (ax.reverse p) m n xj iy
    (blind_flip p xy neg xi) ix sum zero).mpr rfl
  have eq := sep ax.radial ax.1 (half_of_sum p xy) eMark iMark
  exact p.pin (p.double_zero ⟨_,p.origin,eq.symm ▸ xy⟩)

theorem phase_skew (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (qi : AxialPhase Q e f o i) (sep : SeparateOpposites A Q e i)
    (ax : Adjoint Q e f x y) (s : Plus Q e f x y o) : CommutesAt Q e f i x := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨j,ai,ij,neg⟩ := qi
  obtain ⟨_,ix⟩ := p.product ai.radial ax.radial
  obtain ⟨_,xi⟩ := p.product ax.radial ai.radial
  have ab := ai.product p ax ix (blind_flip p s neg xi)
  obtain ⟨_,bw⟩ := ops.solve p.origin ab.1 ab.radial
  obtain ⟨_,wk,zero⟩ := blind_skew p ab bw
  obtain ⟨_,wi⟩ := p.product wk.radial ai.radial
  obtain ⟨_,iw⟩ := p.product ai.radial wk.radial
  have wo := blind_zero h vA ai ij neg sep wk zero wi iw
    (blind_anticommute p ij neg ix xi bw wi iw)
  exact ⟨_,ix,ops.single p.origin (ops.plus_zero ab.1 p.origin) (wo ▸ bw) ▸ xi⟩

#print axioms SeparateOpposites
#print axioms blind_flip
#print axioms blind_skew
#print axioms blind_anticommute
#print axioms blind_zero
#print axioms phase_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
