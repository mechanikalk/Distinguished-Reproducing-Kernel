import NativeRechartMarked

/-! Advancing to a chart and taking a predecessor recovers the compact
reading. Returning to any representative of the initial row suffices. -/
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


def Successor (Q : X → X → Prop) (e f o : X) (L : X → X → X → Prop) (x y z : X) :=
  ((¬ ∃ u, RowChart Q e f o x y u) ∧ z=o) ∨
    ∃ u, RowChart Q e f o x y u ∧ L u y z

theorem predecessor_agree (h : Agree K L) :
    Agree (Predecessor Q e f o K) (Predecessor Q e f o L) :=
  fun _ _ _ => or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (h _ _ _))

theorem successor_agree (h : Agree K L) :
    Agree (Successor Q e f o K) (Successor Q e f o L) :=
  fun _ _ _ => or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (h _ _ _))

theorem successor_partner (t : ChartTest Q e f o) :
    Agree (Successor Q e f o (ChartPartner Q e f o)) (ChartVolume Q e f o) := by
  intro x y z
  have p := t.1.spine
  have pole := chart_pole_iff p t.1.anchor x y
  have edge := chart_edge t.start x y
  have dual := chart_dual t.start
  constructor
  · rintro (⟨h,rfl⟩|⟨u,r,⟨n,_⟩|⟨v,d,k⟩⟩)
    · exact edge.mpr (pole.mp (fun ⟨_,g⟩ => h ⟨_,g.1⟩))
    · exact (n ⟨x,r⟩).elim
    obtain ⟨_,s⟩ := (sum_laws p).reversible.onto y o
    have eq := (chart_undo p d s).same p (chart_undo p r s)
    obtain ⟨_,⟨_,j,m⟩,cu⟩ := (dual _ _ _).mp k
    exact (dual _ _ _).mpr ⟨_,⟨_,⟨j.1,fun a b l => (j.2 a b l).trans (eq b)⟩,m⟩,cu⟩
  intro k
  rcases k.1 with ⟨n,_⟩|⟨u,_,_,g,_⟩
  · have hit := pole.mp n
    exact .inl ⟨fun ⟨_,r⟩ => r.away p hit,
      compact_single p ((dual _ _ _).mp k) ((dual _ _ _).mp (edge.mpr hit))⟩
  exact .inr ⟨u,g.1,.inr ⟨x,g.1,k⟩⟩

#print axioms Successor
#print axioms predecessor_agree
#print axioms successor_agree
#print axioms successor_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
