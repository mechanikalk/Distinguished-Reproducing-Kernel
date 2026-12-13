import NativeRechartDual

/-! A transport fixing the two marked axes preserves every incidence row. -/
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

def AxesRigid (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  ∀ S, Transport K S → S e e → S f f → ∀ x y, S x y → SameRow Q x y

theorem form_rigid (p : Spine Q e f o) (eq : Agree K (Projective.form Q e true)) :
    AxesRigid Q e f K := by
  intro S t se sf x y xy
  have m := Seed.moves p.incidence p.moves
  have read {k a b : X} (sk : S k k) (xa : Projective.pairing Q e x k a)
      (yb : Projective.pairing Q e y k b) : a=b := by
    obtain ⟨_,s⟩ := m.sum_exists p.origin (.inl rfl) xa.1
    have g := (p.incidence.projective_plus p.moves _ _ _).mpr s
    have h := (eq _ _ _).mp ((t.2.2 xy sk _).mp ((eq _ _ _).mpr ⟨_,xa,g⟩))
    obtain ⟨_,u,v⟩ := h
    obtain rfl := pair_unique p u yb
    exact m.cancel p.origin s ((p.incidence.projective_plus p.moves _ _ _).mp v)
  have coords {a b w : X} (g : Grid Q e f a b w) :
      Projective.pairing Q e w e a ∧ Projective.pairing Q e w f b :=
    ⟨pair_grid p g (p.row_zero (.inl rfl)) (adjoint_unit p) (adjoint_zero p)
       (p.unit_right g.1) (p.times_zero_right g.2.1) (m.plus_zero g.1 p.origin),
     pair_grid p g (p.incidence.mark p.origin) (adjoint_zero p) (adjoint_unit p)
       (p.times_zero_right g.1) (p.unit_right g.2.1)
       (m.commute p.origin (m.plus_zero g.2.1 p.origin))⟩
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain rfl := read se (coords gx).1 (coords gy).1
  obtain rfl := read sf (coords gx).2 (coords gy).2
  exact p.labels gx gy

theorem table_rigid (h : Reconstructs Q e f o K) : AxesRigid Q e f K := by
  obtain ⟨s,v⟩ := direct_dual.mp h
  have p := s.1.spine
  have t := first_motions p s.from_contact ((commute_abelian p).mp s.2.1) v
  intro S m
  exact form_rigid p (fun _ _ _ => Iff.rfl) S ((t.1 S).mp m)

#print axioms AxesRigid
#print axioms form_rigid
#print axioms table_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
