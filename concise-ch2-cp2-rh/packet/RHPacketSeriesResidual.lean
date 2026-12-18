import RHPacketSeries

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {I : X → Prop} {H : (X → X → Prop) → X → Prop}

/-- Consecutive triangular counts differ by the newly admitted row.
    Compute their doubles and cancel two on the recovered axis. -/
theorem packet_triangle_step (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nk : IntrinsicSum Q n e k) (kr : IntrinsicSum Q k e r)
    (ht : PacketTriangle Q e o n t) (hv : PacketTriangle Q e o k v) :
    IntrinsicSum Q t r v := by
  obtain ⟨j,l,_,nj,jl,tt,prod⟩ := ht
  obtain ⟨m,p,_,km,mp,vv,next⟩ := hv
  have g := an_group w
  have jk := g.single nj nk
  have lr := g.single ((ag_rows w jk am_refl am_refl).mp jl) kr
  have mr := g.single km kr
  have rp := (ag_rows w mr am_refl am_refl).mp mp
  have rr := am_star_axis w (rc_self w (rc_succ (rc_succ hn nk) kr))
  have rk := aq_comm w (am_move w prod jk lr am_refl) rr
  obtain ⟨_,sq,_⟩ := am_total w rr r
  have left := ag_distrib w kr rk (am_one_right w rr) sq
  have right := ag_distrib w rp sq (am_one_right w rr) (am_move w next mr am_refl am_refl)
  obtain ⟨_,twice⟩ := g.reversible.toProbeSum.total r r
  obtain ⟨_,tr⟩ := g.reversible.toProbeSum.total t r
  have twiceSum := raq_medial w tt twice tr tr (az_rotate w left twice right)
  exact (ag_rows w am_refl am_refl (ri_half_unique w twiceSum vv am_refl)).mp tr

/-- At degree zero the line, frame and three-line coefficients are one. -/
theorem packet_series_zero (w : rw_marked Q e o f M D P) (rd : Aligned Q e d) (z : X) :
    (rpow_at Q e o d o z ↔ SameRow Q z e) ∧
    (PacketFrame Q e o d o z ↔ SameRow Q z e) ∧
    (PacketTriple Q e o d o z ↔ SameRow Q z e) := by
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨r,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have tri : PacketTriangle Q e o o e := ⟨e,r,r,oe,ee,ee,am_one_left⟩
  refine ⟨rpow_zero_iff w rd am_refl,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨_,_,h,s,m⟩
    exact am_congr w m am_one_left ((rpow_zero_iff w rd am_refl).mp h) ((an_group w).single s oe)
  · intro ze
    exact ⟨e,e,rpow_zero rd,oe,am_move w am_one_left am_refl am_refl (am_rev ze)⟩
  · rintro ⟨_,_,h,t,m⟩
    exact am_congr w m am_one_left ((rpow_zero_iff w rd am_refl).mp h)
      (packet_triangle_unique w t tri)
  intro ze
  exact ⟨e,e,rpow_zero rd,tri,am_move w am_one_left am_refl am_refl (am_rev ze)⟩

/-- Coefficientwise multiplication of the frame by 1-dt gives
    the line. The equation is a + b = y with a = d times the
    preceding frame coefficient and b the next line coefficient. -/
theorem packet_frame_step (w : rw_marked Q e o f M D P)
    (nk : IntrinsicSum Q n e k) (prev : PacketFrame Q e o d n x)
    (next : PacketFrame Q e o d k y) (dx : am_mul Q e o d x a) (b : X) :
    rpow_at Q e o d k b ↔ IntrinsicSum Q a b y := by
  obtain ⟨p,j,np,nj,pj⟩ := prev
  obtain ⟨q,r,kq,kr,qr⟩ := next
  have dp := (rpow_step w np nk).mp kq
  have qk := am_compose w dp (am_move w pj am_refl ((an_group w).single nj nk) am_refl) dx
  have eq := ag_distrib w kr qk (am_one_right w (rpow_axis w kq)) qr
  exact ⟨fun kb => (ag_rows w am_refl (rpow_unique w kq kb) am_refl).mp eq,
    fun ab => rpow_move w kq am_refl am_refl ((an_group w).cancel eq ab am_refl)⟩

/-- Removing a line from the rank-three kernel gives the entire
    frame graph, even before a specific sign is selected. -/
theorem packet_triple_step (w : rw_marked Q e o f M D P)
    (nk : IntrinsicSum Q n e k) (prev : PacketTriple Q e o d n x)
    (next : PacketTriple Q e o d k y) (dx : am_mul Q e o d x a) (b : X) :
    PacketFrame Q e o d k b ↔ IntrinsicSum Q a b y := by
  obtain ⟨p,t,np,ht,pt⟩ := prev
  obtain ⟨q,v,kq,hv,qv⟩ := next
  obtain ⟨r,kr⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨c,qr,_⟩ := am_total w (rpow_axis w kq) r
  have qt := am_compose w ((rpow_step w np nk).mp kq) pt dx
  have eq := ag_distrib w (packet_triangle_step w (rpow_count np) nk kr ht hv) qt qr qv
  constructor
  · rintro ⟨l,m,kl,km,lm⟩
    have cb := am_congr w qr lm (rpow_unique w kq kl) ((an_group w).single kr km)
    exact (ag_rows w am_refl cb am_refl).mp eq
  intro ab
  exact ⟨q,r,kq,kr,am_move w qr am_refl am_refl ((an_group w).cancel eq ab am_refl)⟩

/-- Coefficient identities for multiplication by 1-dt, starting
    at the unit series and proceeding through three line factors. -/
def PacketResidual (Q : X → X → Prop) (e o d : X) :=
  let A := rpow_at Q e o d
  let B := PacketFrame Q e o d
  let C := PacketTriple Q e o d
  (∀ z, (A o z ↔ SameRow Q z e) ∧ (B o z ↔ SameRow Q z e) ∧ (C o z ↔ SameRow Q z e)) ∧
  ∀ n k, IntrinsicSum Q n e k →
    (∀ x z, A n x → (A k z ↔ am_mul Q e o d x z)) ∧
    (∀ x y a b, B n x → B k y → am_mul Q e o d x a → (A k b ↔ IntrinsicSum Q a b y)) ∧
    (∀ x y a b, C n x → C k y → am_mul Q e o d x a → (B k b ↔ IntrinsicSum Q a b y))

theorem packet_residual (w : rw_marked Q e o f M D P) (rd : Aligned Q e d) :
    PacketResidual Q e o d := by
  unfold PacketResidual
  intro A B C
  refine ⟨packet_series_zero w rd,?_⟩
  intro n k nk
  exact ⟨fun _ _ p => rpow_step w p nk,
    fun _ _ _ b x y a => packet_frame_step w nk x y a b,
    fun _ _ _ b x y a => packet_triple_step w nk x y a b⟩

#print axioms packet_triangle_step
#print axioms packet_series_zero
#print axioms packet_frame_step
#print axioms packet_triple_step
#print axioms PacketResidual
#print axioms packet_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
