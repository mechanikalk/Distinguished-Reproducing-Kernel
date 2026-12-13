import NativeContinuityEstimate

/-! Rewrite metric balls as bounds on translations. The remainder is a norm. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

theorem ball_from (add : Plus Q e f y d x) (hd : Bound Q e f d t) :
    Ball Q e x y t := by
  have p := m.panel
  obtain ⟨a,b,⟨u,cu,mul⟩,⟨w,v,cv,prod⟩,sum⟩ := hd
  exact .inr ⟨d,a,w,b,(p.plus_iff _ _ _).mpr add,
    ⟨_,(p.star_iff _ _).mpr cu,(p.times_iff _ _ _).mpr mul⟩,
    ⟨_,(p.star_iff _ _).mpr cv,(p.times_iff _ _ _).mpr prod⟩,(p.plus_iff _ _ _).mpr sum⟩

theorem ball_iff (ry : Radial Q e y) (ht : Positive Q e t) :
    Ball Q e x y t ↔ ∃ d, Plus Q e f y d x ∧ Bound Q e f d t := by
  have p := m.panel
  have norm (u v : X) : Flow.SquareNorm Q e u v ↔ NormGraph Q e f u v :=
    exists_congr fun _ => and_congr (p.star_iff _ _) (p.times_iff _ _ _)
  constructor
  · rintro (rfl|⟨d,a,w,b,sub,na,nb,add⟩)
    · obtain ⟨o,ho⟩ := m.tests.origin
      exact ⟨o,p.moves.plus_zero ry ho,bound_zero m ho ht⟩
    · exact ⟨d,(p.plus_iff _ _ _).mp sub,a,b,(norm _ _).mp na,⟨w,(norm _ _).mp nb⟩,
        (p.plus_iff _ _ _).mp add⟩
  · rintro ⟨_,add,b⟩
    exact ball_from m add b

theorem ball_to (ht : Positive Q e t) (add : Plus Q e f y d x)
    (near : Ball Q e x y t) : Bound Q e f d t := by
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,k,b⟩ := (ball_iff m ((m.panel.plus_iff _ _ _).mpr add).1 ht).mp near
  exact m.panel.moves.cancel ho k add ▸ b

theorem ball_reverse (ht : Positive Q e t) (near : Ball Q e x y t) : Ball Q e y x t := by
  have p := m.panel
  obtain ⟨o,ho⟩ := m.tests.origin
  rcases near with eq|⟨d,a,w,b,sub,na,nb,add⟩
  · exact .inl eq.symm
  obtain ⟨_,opp⟩ := p.moves.solve ho sub.2.1 (zero_axis ho)
  have back := Gap.ungroup p ((p.plus_iff _ _ _).mp sub) opp (p.moves.plus_zero sub.1 ho)
  exact ball_from m back (bound_opp m (ball_to m ht ((p.plus_iff _ _ _).mp sub)
    (.inr ⟨d,a,w,b,sub,na,nb,add⟩)) ⟨o,ho,opp⟩)

theorem finite_near (hy : Finite Q e f y) (ht : Positive Q e t) (near : Ball Q e x y t) :
    Finite Q e f x := by
  have ry : Radial Q e y := by
    obtain ⟨_,_,_,_,n,_⟩ := hy
    exact norm_input n
  obtain ⟨_,add,d⟩ := (ball_iff m ry ht).mp near
  exact finite_add m hy ⟨_,ht,d⟩ add

#print axioms ball_from
#print axioms ball_iff
#print axioms ball_to
#print axioms ball_reverse
#print axioms finite_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
