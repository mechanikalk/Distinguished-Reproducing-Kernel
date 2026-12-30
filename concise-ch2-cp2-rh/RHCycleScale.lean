import RHCycleWalk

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

/-- Multiplying a row and column separately changes the edge quotient
    by just the ratio of the two column factors. -/
theorem outgoing_factor (w : rw_marked Q e o f M D P)
    (ni : ¬ SameRow Q i o) (nd : ¬ SameRow Q d o) (rd : Aligned Q e d)
    (rp : Aligned Q e p) (rq : Aligned Q e q)
    (ip : am_mul Q e o i p m) (iq : am_mul Q e o i q n)
    (md : am_mul Q e o m d u) (nr : am_mul Q e o n r v)
    (bd : am_mul Q e o b d r) (au : am_mul Q e o a u v) :
    ∃ s, am_mul Q e o p a s ∧ am_mul Q e o q b s := by
  have ra := ad_axis w au
  obtain ⟨l,am,_⟩ := am_total w ra m
  obtain ⟨k,nb,_⟩ := am_total w (ad_axis w nr) b
  have lk := (am_cancel w nd (aq_comm w (am_compose w am md au) rd)
    (aq_comm w (am_compose w nb bd nr) rd)).mpr am_refl
  obtain ⟨s,ap,_⟩ := am_total w ra p
  obtain ⟨t,qb,_⟩ := am_total w rq b
  obtain ⟨_,is',_⟩ := am_total w (ad_axis w ip) s
  obtain ⟨_,it,_⟩ := am_total w (ad_axis w ip) t
  have eq := az_actions w (ap_star_add w) ip am ap is'
  have eq' := am_assoc w iq qb nb it
  have ts := (am_cancel w ni it is').mpr (am_trans (am_rev eq') (am_trans (am_rev lk) eq))
  exact ⟨s,aq_comm w ap rp,am_move w qb am_refl am_refl ts⟩

theorem cycle_edge_scale (w : rw_marked Q e o f M D P)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o)
    (one : hs_smul Q e o i A₁ B₁) (two : hs_smul Q e o j A₂ B₂)
    (ip : am_star Q e o i p) (jq : am_star Q e o j q)
    (h : CycleEdge Q e o sign A₁ A₂ b) :
    (∃ a, CycleEdge Q e o sign B₁ B₂ a) ∧
    ∀ a, CycleEdge Q e o sign B₁ B₂ a →
      ∃ s, am_mul Q e o p a s ∧ am_mul Q e o q b s := by
  obtain ⟨d,r,aa,ab,nd,live,bd⟩ := h
  obtain ⟨m,im,_⟩ := am_total w (ad_axis w one.1) p
  obtain ⟨n,in',_⟩ := am_total w (ad_axis w one.1) q
  obtain ⟨u,md,uu⟩ := gram_factor w aa one one ip im
  obtain ⟨v,nr,uv⟩ := gram_factor w ab one two jq in'
  have nm := aq_live w im ni (fun z => ni ((aq_star_zero w ip).mp z))
  have nn := aq_live w in' ni (fun z => nj ((aq_star_zero w jq).mp z))
  exact ⟨cycle_edge_exists w uu uv (aq_live w md nm nd) (aq_live w nr nn live),
    fun _ g => outgoing_factor w ni nd (hs_axis w aa) (am_star_axis w (am_star_rev w ip))
      (am_star_axis w (am_star_rev w jq)) im in' md nr bd ((cycle_edge_at w uu uv).mp g).2.2⟩

theorem cycle_descent (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (change : ∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (A i) (B i))
    (h : CycleProduct Q e o sign A F x) : CycleProduct Q e o sign B F x := by
  let U' := fun i j => CycleEdge Q e o sign (A i) (A j)
  let V' := fun i j => CycleEdge Q e o sign (B i) (B j)
  let W' := fun i p => ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (A i) (B i) ∧ am_star Q e o l p
  have weights : ∀ i, ∃ p, W' i p ∧ ¬ SameRow Q p o := by
    intro i
    obtain ⟨l,nl,ab⟩ := change i
    obtain ⟨p,_,lp,_⟩ := am_star_total w (ad_axis w ab.1)
    exact ⟨p,⟨l,nl,ab,lp⟩,fun h => nl ((aq_star_zero w lp).mp h)⟩
  have step : ∀ i j b, U' i j b → ∃ a, V' i j a ∧ Aligned Q e a := by
    intro i j b hb
    obtain ⟨_,⟨_,ni,one,ip⟩,_⟩ := weights i
    obtain ⟨_,⟨_,nj,two,jq⟩,_⟩ := weights j
    obtain ⟨a,ha⟩ := (cycle_edge_scale w ni nj one two ip jq hb).1
    exact ⟨a,ha,(cycle_edge_live w ha).1⟩
  obtain ⟨y,g,_⟩ := word_lift w path step h
  have eq : y = x := by
    refine pin (rw_exact pin (cycle_live w path h).1) (closed_telescope (U:=V') (V:=U') w path weights ?_ g h)
    rintro i j a b ha hb p q ⟨_,ni,one,ip⟩ ⟨_,nj,two,jq⟩
    exact (cycle_edge_scale w ni nj one two ip jq hb).2 a ha
  cases eq
  exact g

theorem cycle_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (change : ∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (A i) (B i)) :
    CycleProduct Q e o sign A F x ↔ CycleProduct Q e o sign B F x := by
  refine ⟨cycle_descent w pin path change,cycle_descent w pin path ?_⟩
  intro i
  obtain ⟨l,nl,ab⟩ := change i
  obtain ⟨m,rm,nm,_,_,ml,_⟩ := am_inverse w (ad_axis w ab.1) nl
  have back {a b : X} (la : am_mul Q e o l a b) : am_mul Q e o m b a := by
    obtain ⟨_,mb,_⟩ := am_total w rm b
    exact am_move w mb am_refl am_refl (am_congr w (am_compose w ml la mb) am_one_left am_refl am_refl)
  exact ⟨m,nm,back ab.1,back ab.2⟩

#print axioms outgoing_factor
#print axioms cycle_edge_scale
#print axioms cycle_descent
#print axioms cycle_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
