import NativeRechartScalar

/-! To add to a nonzero left input, express the right input as its
multiple and use the pivot factor to advance that multiplier by one. -/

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


def FactorPlus (Q : X → X → Prop) (e f o x y z : X) :=
  (x=o ∧ Radial Q e y ∧ y=z) ∨ ∃ u v, FactorTimes Q e f o x u y ∧
    RowFactor Q e f o u e v ∧ FactorTimes Q e f o x v z

theorem factor_plus (h : ChartSample Q e f o) (x y z : X) :
    FactorPlus Q e f o x y z ↔ ShiftAdd Q e f o x y z := by
  have p := h.spine
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves x y z
  refine Iff.trans ?_ (add.symm.trans (shift_add p x y z).symm)
  constructor
  · rintro (⟨rfl,ry,rfl⟩|⟨u,v,s,t,w⟩)
    · exact m.commute p.origin (m.plus_zero ry p.origin)
    have xu := (factor_times h _ _ _).mp s
    obtain ⟨rx,ru⟩ := product_axes xu
    exact p.left_dist ((factor_step h ru _).mp t) (p.unit_right rx) xu
      ((factor_times h _ _ _).mp w)
  intro s
  obtain ⟨rx,ry,_,_⟩ := add.mpr s
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact .inl ⟨rfl,ry,p.incidence.single p.moves (m.commute p.origin (m.plus_zero ry p.origin)) s⟩
  obtain ⟨u,ru,xu,_⟩ := p.divide_left rx nx ry
  obtain ⟨v,uv⟩ := m.sum_exists p.origin (.inl rfl) ru
  obtain ⟨_,xv⟩ := p.product rx uv.1
  have eq := p.incidence.single p.moves (p.left_dist uv (p.unit_right rx) xu xv) s
  exact .inr ⟨u,v,(factor_times h _ _ _).mpr xu,(factor_step h ru v).mpr uv,
    (factor_times h _ _ _).mpr (eq ▸ xv)⟩

#print axioms FactorPlus
#print axioms factor_plus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
