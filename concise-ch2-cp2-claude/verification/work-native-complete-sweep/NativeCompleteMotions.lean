import NativeHomogeneousDual

/-! A thin inverse fibre on the marked ray separates incidence rows through the two sections. -/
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

variable {M N D : X → X → Prop}

def MovesInto (Q : X → X → Prop) (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ D y, Transport K D ∧ Bridge Q Q D ∧ D x y ∧ Radial Q e y ∧
    ∀ z, D z y → ¬ x≠z

theorem motion_thin (ho : Origin Q o) (b : TwoSections Q e f o) (ax : ExchangeAxes Q e f)
    (g : MovesInto Q K e) : Thin Q := by
  intro x w same apart
  obtain ⟨_,s,ef,_⟩ := ax
  have ne : ¬ Origin Q e := by
    intro he
    have hf := (s.origin ef).mp he
    have collapse (z : X) : z=o := by
      have hz : Origin Q z := fun t =>
        b.2.2 z t (swap_radial (zero_axis he)) (swap_radial (zero_axis hf))
      have empty (j : X) : Same Q j o z := fun t _ =>
        ⟨fun h => (ho t h).elim,fun h => (hz t h).elim⟩
      exact (b.2.1 z (empty f)).1 (empty e)
    exact apart ((collapse x).trans (collapse w).symm)
  have nf : ¬ Origin Q f := fun h => ne ((s.origin ef).mpr h)
  obtain ⟨D,y,_,d,xy,ry,pin⟩ := g x
  obtain ⟨v,wv⟩ := d.left w
  have rows : SameRow Q y v := by
    intro t
    obtain ⟨_,mt⟩ := d.right t
    exact (d.edge xy mt).symm.trans ((same _).trans (d.edge wv mt))
  have low : Same Q f o y := fun t rt =>
    ⟨fun h => (ho t h).elim,fun h => (b.2.2 y t ry rt h).elim⟩
  obtain ⟨_,_,_,check⟩ := section_pin ne nf b y
  have eq : v=y := (check v (link low (fun t _ => rows t))
    (fun t _ => (rows t).symm)).trans (check y low ident).symm
  exact pin w (eq ▸ wv) apart

theorem motion_sweep (g : MovesInto Q K e) : Sweep Q e := by
  intro x _
  obtain ⟨_,_,_,d,xy,ry,_⟩ := g x
  exact ⟨_,_,d,xy,ry⟩

theorem datum_moves (d : Datum K e f o) : MovesInto (KernelEdges K) K e := by
  intro x
  obtain ⟨_,_,t,h⟩ := d.1.2.2.2.2 x
  exact ⟨_,_,t,t.bridge,h⟩

#print axioms MovesInto
#print axioms motion_thin
#print axioms motion_sweep
#print axioms datum_moves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
