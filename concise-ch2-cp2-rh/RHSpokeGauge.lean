import RHMirrorTriangle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}

/-- A nonzero spoke determines its own unit multiplier. One such
    multiplier is used for the whole vertex, independently of the walk. -/
theorem spoke_gauge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : hs_form Q e o sign A₁ A₂ a) (na : ¬ SameRow Q a o) :
    ∃ p u B, ro_positive Q e o p ∧ NormAt Q e o u e ∧ am_mul Q e o p u a ∧
      hs_smul Q e o u A₂ B ∧ hs_form Q e o sign A₁ B p ∧
      ∀ q v, ro_positive Q e o q → am_mul Q e o q v a → NormAt Q e o v e → q = p ∧ v = u := by
  obtain ⟨n,an'⟩ := scalar_norm w (hs_axis w h)
  obtain ⟨p,u,pp,_,pu,unit,uniq⟩ := normalize w pin (hs_axis w h) na an'
  have nu := unit
  obtain ⟨v,uv,prod⟩ := unit
  have ru := ad_axis w prod
  obtain ⟨b,ub,_⟩ := am_total w ru A₂.1
  obtain ⟨y,uy,_⟩ := am_total w ru A₂.2
  obtain ⟨t,va,_⟩ := am_total w (ad_axis w (am_reverse w prod)) a
  have eq := am_assoc w (am_reverse w prod) (aq_comm w pu ru) am_one_left va
  exact ⟨p,u,(b,y),pp,nu,pu,⟨ub,uy⟩,hs_second w h uv ub uy
    (am_move w va am_refl am_refl (am_rev eq)),uniq⟩

theorem word_total (w : rw_marked Q e o f M D P)
    (path : EdgeWord Q e o α β F)
    (edge : ∀ i j, ∃ x, U i j x ∧ Aligned Q e x) : ∃ x, F U x ∧ Aligned Q e x := by
  refine path (fun _ _ W => ∃ x, W U x ∧ Aligned Q e x) edge ?_
  rintro _ j k W ⟨x,hx,rx⟩
  obtain ⟨y,hy,ry⟩ := edge j k
  obtain ⟨t,xy,_⟩ := am_total w rx y
  exact ⟨t,⟨x,y,hx,hy,xy⟩,am_closed w xy ry⟩

theorem ball_cycle (w : rw_marked Q e o f M D P)
    (path : EdgeWord Q e o α β F) {Y : ι → X}
    (ball : ∀ i, rball Q e o (Y i)) :
    ∃ x, CycleProduct Q e o false (fun i => (e,Y i)) F x := by
  let E := fun i j => CycleEdge Q e o false (e,Y i) (e,Y j)
  have edge : ∀ i j, ∃ x, E i j x ∧ Aligned Q e x := by
    intro i j
    have live : ¬ hs_form Q e o false (e,Y i) (e,Y j) o :=
      fun h => rball_avoid w (ball i) (ball j) ((hs_boundary w).mp h)
    obtain ⟨_,aa⟩ := hs_total w false am_unit am_unit (Y i) (Y i)
    obtain ⟨_,ab⟩ := hs_total w false am_unit am_unit (Y i) (Y j)
    obtain ⟨x,hx⟩ := cycle_edge_exists w (A₁:=(e,Y i)) (A₂:=(e,Y j)) aa ab
      ((hs_ball w aa).mp (ball i)).2 (fun h => live ((hs_zero w ab).mp h))
    exact ⟨x,hx,(cycle_edge_live w hx).1⟩
  obtain ⟨x,hx,_⟩ := word_total w path edge
  exact ⟨x,hx⟩

theorem compact_cycle (w : rw_marked Q e o f M D P)
    (path : EdgeWord Q e o α β F) {Y : ι → X} :
    (∃ x, CycleProduct Q e o true (fun i => (e,Y i)) F x) ↔
      Visits e F (fun i j => ¬ hs_pair Q e o true e (Y i) e (Y j) o) := by
  let E := fun i j => CycleEdge Q e o true (e,Y i) (e,Y j)
  let D := fun i j a => (¬ hs_pair Q e o true e (Y i) e (Y j) o) ∧ a = e
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨p,hp,_⟩ := word_lift (U:=E) (V:=D) w path (by
      rintro i j _ ⟨_,_,_,ab,_,na,_⟩
      exact ⟨e,⟨fun g => na (hs_unique w ab g),rfl⟩,am_unit⟩) h
    exact ⟨p,hp⟩
  rintro ⟨p,hp⟩
  obtain ⟨x,hx,_⟩ := word_lift (U:=D) (V:=E) w path (by
    intro i j _ h
    obtain ⟨t,ht⟩ := (cycle_edge_domain w (sign:=true) (A₁:=(e,Y i)) (A₂:=(e,Y j))
      am_unit am_unit).mpr ⟨fun z => am_one_live w ((hs_anisotropic w).mp z).1,h.1⟩
    exact ⟨t,ht,(cycle_edge_live w ht).1⟩) hp
  exact ⟨x,hx⟩

#print axioms spoke_gauge
#print axioms word_total
#print axioms ball_cycle
#print axioms compact_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
