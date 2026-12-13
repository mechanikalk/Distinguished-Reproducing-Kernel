import NativePairedActionsDual

/-! At a radial input, applying a paired move then sliding by its result
gives the same advance as the dilation test. The coupled iteration keeps
both the measured point and the clock on that axis. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Generation
open NativeIncidencePlane (Radial Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {K : X → X → X → Prop} {U : X → X → Prop}
variable {e f o a b x y z t : X}

def Step (K : X → X → X → Prop) (e f o a x y : X) :=
  ∃ u, Apply K e o a x u ∧ ShiftBy (KernelEdges K) e f o x u y
def Track (K : X → X → X → Prop) (e f o a z t : X) :=
  ∀ P : X → X → Prop, P e e →
    (∀ i j b c, P i j → Step K e f o a i b → Step K e f o e j c → P b c) → P z t

variable (d : Frame K e f o)
include d

theorem step_iff (h : Plus (KernelEdges K) e f e a b) :
    Step K e f o a x y ↔ Times (KernelEdges K) e f b x y := by
  have p := d.spine
  constructor
  · rintro ⟨_,apply',s⟩
    obtain ⟨_,m⟩ := p.product h.1 apply'.1
    have sum := p.right_dist h (p.unit_left apply'.1) (d.apply_iff.mp apply') m
    exact p.incidence.single p.moves sum (shift_sum p s) ▸ m
  · intro m
    have rx := (product_axes m).2
    obtain ⟨_,ax⟩ := p.product ((join_iff p).mpr h).2.1 rx
    exact ⟨_,d.apply_iff.mpr ax,(shift_iff p).mpr (p.right_dist h (p.unit_left rx) ax m)⟩

theorem step_advance (u : Dilation (KernelEdges K) U) (ua : U e a)
    (rx : Radial (KernelEdges K) e x) :
    Step K e f o a x y ↔ Advance (KernelEdges K) e U Eq x y := by
  have p := d.spine
  have re : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨_,h⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re (u.ray ua)
  exact (step_iff d h).trans
    (advance_iff p u (identity_dilation _) ua rfl (p.unit_right (u.ray ua)) h rx).symm

theorem track_iff (u : Dilation (KernelEdges K) U) (ua : U e a) :
    Track K e f o a z t ↔ Path (KernelEdges K) e U Eq z t := by
  have one := identity_dilation (KernelEdges K)
  constructor
  · intro g P init next
    refine g P init ?_
    intro i j b c prev step tick
    have rx : Radial (KernelEdges K) e i := step.elim (fun _ h => h.1.1)
    have ry : Radial (KernelEdges K) e j := tick.elim (fun _ h => h.1.1)
    exact next _ _ _ _ prev (.inl ((step_advance d u ua rx).mp step))
      ((step_advance d one rfl ry).mp tick)
  · intro g P init next
    let R := fun i j => Radial (KernelEdges K) e i ∧ Radial (KernelEdges K) e j ∧ P i j
    suffices R z t from this.2.2
    refine g R ⟨.inl rfl,.inl rfl,init⟩ ?_
    intro i j b c prev alt tick
    have adv : Advance (KernelEdges K) e U Eq i b := alt.elim id advance_identity.mpr
    exact ⟨adv.1,tick.1,next _ _ _ _ prev.2.2 ((step_advance d u ua prev.1).mpr adv)
      ((step_advance d one rfl prev.2.1).mpr tick)⟩

#print axioms Step
#print axioms Track
#print axioms step_iff
#print axioms step_advance
#print axioms track_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
