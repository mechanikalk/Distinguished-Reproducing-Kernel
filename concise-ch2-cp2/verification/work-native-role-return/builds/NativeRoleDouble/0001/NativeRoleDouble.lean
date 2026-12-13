import NativeRoleSelection
import NativeRoleParity

/-! Join two power tables on the same geometry. The scan has a successful return although the minimality test fails. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def TwoPowers (Q : X → X → Prop) (e f o h j x y z : X) :=
  AtIndex Q e f o h x y z ∨ AtIndex Q e f o j x y z

theorem two_powers_union (Q : X → X → Prop) (e f o h j : X) :
    Agree (TwoPowers Q e f o h j) (PowerUnion Q e f o (fun u => u=h ∨ u=j)) := by
  intro x y z
  constructor
  · exact fun k => k.elim (fun l => ⟨h,.inl rfl,l⟩) (fun l => ⟨j,.inr rfl,l⟩)
  rintro ⟨_,rfl|rfl,l⟩
  · exact .inl l
  exact .inr l

theorem two_degrees (p : Spine Q e f o) (two : Plus Q e f e e h) (three : Plus Q e f h e j) :
    Degrees Q e (fun u => u=h ∨ u=j) := by
  refine ⟨⟨h,.inl rfl⟩,?_⟩
  rintro _ (rfl|rfl)
  · exact second_point p two
  exact third_point p two three

theorem adjacent_distinct (p : Spine Q e f o) (three : Plus Q e f h e j) : h≠j := by
  intro eq
  subst j
  have ops := Seed.moves p.incidence p.moves
  have eo := ops.cancel p.origin three (ops.plus_zero
    ((p.incidence.projective_plus p.moves _ _ _).mpr three).1 p.origin)
  exact p.unit (eo.symm ▸ p.origin)

theorem two_return (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (three : Plus Q e f h e j) :
    Returning Q (TwoPowers Q e f o h j) e f o ∧
      ¬ MinimalReturn Q (TwoPowers Q e f o h j) e f o := by
  have p := d.1.geometry.spine
  have deg := two_degrees p two three
  have eq := two_powers_union Q e f o h j
  refine ⟨⟨union_diagonal d deg eq,(union_return_iff d two three deg eq).mpr (.inr rfl)⟩,?_⟩
  intro m
  exact adjacent_distinct p three (((least_degree_iff d two three deg eq).mp m h).mp (.inl rfl))

theorem two_labels (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (three : Plus Q e f h e j) :
    let K := TwoPowers Q e f o h j
    ∃ t u, K e e t ∧ K e e u ∧ t≠u ∧ ¬ Renew Q e f o e e t := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  have sh := second_point p two
  have sj := third_point p two three
  obtain ⟨t,_,ht⟩ := successor_clock p a c two sh
  obtain ⟨u,_,ju⟩ := successor_clock p a c two sj
  refine ⟨t,u,.inl ((degree_diagonal p a c two sh t).mpr ht),
    .inr ((degree_diagonal p a c two sj u).mpr ju),?_,?_⟩
  · rintro rfl
    exact adjacent_distinct p three (panel_clock_injective p a two ht ju)
  intro k
  have l := ((third_renew d two three) e e t).mpr k
  exact adjacent_distinct p three
    (panel_clock_injective p a two ht ((degree_diagonal p a c two sj t).mp l))

#print axioms TwoPowers
#print axioms two_powers_union
#print axioms two_degrees
#print axioms adjacent_distinct
#print axioms two_return
#print axioms two_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
