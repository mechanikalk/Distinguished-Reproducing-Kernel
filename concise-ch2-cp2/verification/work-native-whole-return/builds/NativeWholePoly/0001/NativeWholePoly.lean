import NativeWholePolyLevel

/-! Generated translates separate every positive generated power. -/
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
variable {h : X} {F G H : X → X → Prop} {L : (X → X → Prop) → Prop}

def PolyPower (Q : X → X → Prop) (e f x j : X) (F : X → X → Prop) :=
  ∀ t u z, Radial Q e t → Plus Q e f t x u → F t z → StripPower Q e f u j z

theorem poly_level_power (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (mj : Mark Q e j) :
    ∃ L, PolyLevel Q e f L ∧ ∀ x, Radial Q e x → ∃ F, L F ∧ PolyPower Q e f x j F := by
  have ops := Seed.moves p.incidence p.moves
  have ar := shear_arithmetic p a c
  refine mj.induction (fun j => ∃ L, PolyLevel Q e f L ∧ ∀ x, Radial Q e x →
    ∃ F, L F ∧ PolyPower Q e f x j F) ?_ ?_
  · intro k hk
    refine ⟨_,poly_unit_level p,fun _ _ => ⟨fun _ z => z=e,fun _ _ => Iff.rfl,?_⟩⟩
    rintro _ _ _ _ tx rfl
    exact ⟨tx.1,fun _ init _ => init k hk⟩
  rintro b j _ ⟨L,l,ih⟩ step
  refine ⟨_,poly_next_level p a c l,?_⟩
  intro x rx
  obtain ⟨F,lf,hf⟩ := ih x rx
  refine ⟨_,l.grow F lf x o rx (zero_axis p.origin),?_⟩
  rintro t u z rt tx ⟨v,_,w,ft,sum,mul,op⟩
  obtain rfl := p.incidence.single p.moves tx sum
  have wz := p.incidence.single p.moves
    (ops.commute p.origin (ops.plus_zero (product_axis mul) p.origin)) op
  exact ⟨tx.1,fun R init next =>
    next b j v z ((hf t u v rt tx ft).2 R init next)
      ((ar.plus _ _ _).mpr ((p.incidence.projective_plus p.moves _ _ _).mp step))
      ((ar.times _ _ _).mpr (wz ▸ mul))⟩

theorem poly_zero_power (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (mj : SuccessorPoint Q e j) : StripPower Q e f o j o := by
  obtain ⟨k,mk,inc⟩ := mj
  have ar := shear_arithmetic p a c
  have ro : Radial Q e o := zero_axis p.origin
  obtain ⟨v,rv,g,_⟩ := ar.iterate ro mk
  exact ⟨ro,fun R init next => next k j v o (g.2 R init next)
    ((ar.plus _ _ _).mpr ((p.incidence.projective_plus p.moves _ _ _).mp inc))
    ((ar.times _ _ _).mpr (p.times_zero_right rv))⟩

theorem power_separation (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (mj : SuccessorPoint Q e j) (rx : Radial Q e x) (ry : Radial Q e y)
    (agree : ∀ t u v z, Mark Q e t → Plus Q e f t x u → Plus Q e f t y v →
      StripPower Q e f u j z → StripPower Q e f v j z) : x=y := by
  have ops := Seed.moves p.incidence p.moves
  have ar := shear_arithmetic p a c
  have mark : Mark Q e j := by
    obtain ⟨_,g,inc⟩ := mj
    exact g.step inc
  obtain ⟨L,l,all⟩ := poly_level_power p a c mark
  obtain ⟨F,lf,fx⟩ := all x rx
  obtain ⟨G,lg,gy⟩ := all y ry
  have sep : ∀ t, Radial Q e t → PolyAgrees Q e F G t := by
    refine l.separate F G lf lg o (Mark.zero p.origin) ?_
    intro t k mk ok i b _ _ fi gb
    have mt := mark_add p (Mark.zero p.origin) mk ok
    obtain ⟨u,tx⟩ := ops.sum_exists p.origin mt.radial rx
    obtain ⟨v,ty⟩ := ops.sum_exists p.origin mt.radial ry
    obtain ⟨_,_,_,un⟩ := ar.iterate ty.1 mark
    have vi := agree t u v i mt tx ty (fx t u i mt.radial tx fi)
    exact (un i vi).trans (un b (gy t v b mt.radial ty gb)).symm
  obtain ⟨t,xt⟩ := ops.solve p.origin rx (zero_axis p.origin)
  have tx := ops.commute p.origin xt
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr tx).1
  obtain ⟨v,ty⟩ := ops.sum_exists p.origin rt ry
  obtain ⟨_,ri,fi⟩ := l.total F lf t rt
  obtain ⟨_,rb,gb⟩ := l.total G lg t rt
  obtain rfl := sep t rt _ _ ri rb fi gb
  obtain ⟨_,_,_,un⟩ := ar.iterate tx.1 mark
  have iz := (un _ (fx t o _ rt tx fi)).trans (un _ (poly_zero_power p a c mj)).symm
  rcases p.split ty.1 with hv|nv
  · exact ops.cancel p.origin tx (p.pin hv ▸ ty)
  have nz := (gy t v _ rt ty gb).2 (fun _ z => ¬ Origin Q z) (fun _ _ => p.unit)
    (fun _ _ _ _ nz _ mul => p.product_nonzero nz nv ((ar.times _ _ _).mp mul))
  exact (nz (iz.symm ▸ p.origin)).elim

#print axioms PolyPower
#print axioms poly_level_power
#print axioms poly_zero_power
#print axioms power_separation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
