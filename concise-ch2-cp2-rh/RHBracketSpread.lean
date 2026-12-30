import RHProjectorBracket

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- κ is measured by the two compositions alone. Twice εκ cancels
    the trace of the squared commutator. -/
def BracketSpread (Q : X → X → Prop) (e o f : X) (sign : Bool) (A B : X × X) (k : X) :=
  ∃ t l v, CarrierTrace Q e o f (Chain (ProjectorBracket Q e o sign A B)
    (ProjectorBracket Q e o sign A B)) t ∧ hs_sign Q o sign k l ∧
    IntrinsicSum Q l l v ∧ IntrinsicSum Q v t o

theorem bracket_cancel (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pair : GramCross Q e o sign A B B A a) (qa : IntrinsicSum Q q a e)
    (aq : am_mul Q e o a q r)
    (tr : CarrierTrace Q e o f (Chain (ProjectorBracket Q e o sign A B)
      (ProjectorBracket Q e o sign A B)) t) (rr : IntrinsicSum Q r r v) :
    IntrinsicSum Q v t o := by
  have ra := ad_axis w aq
  obtain ⟨b,sq,_⟩ := am_total w ra a
  obtain ⟨_,_,ac,bd,ct⟩ := commutator_square w pin pair sq tr
  have br := ag_distrib w (an_swap w qa) sq aq (am_one_right w ra)
  have dv := raq_medial w br br bd rr ac
  have g := an_group w
  obtain ⟨_,vt⟩ := g.reversible.toProbeSum.total v t
  have eq := g.cancel (az_rotate w dv vt ct) (g.reversible.toProbeSum.zero g.origin _).2 am_refl
  exact (ag_rows w am_refl am_refl eq).mp vt

/-- For every nonisotropic pair, κ is ε times quadrance times the
    complementary reading. A zero mixed entry is permitted. -/
theorem bracket_spread (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o sign A.1 A.2 B.1 B.2 q a) :
    BracketSpread Q e o f sign A B k ↔ ∃ r, am_mul Q e o a q r ∧ hs_sign Q o sign r k := by
  obtain ⟨pair,qa⟩ := (gram_read (A₁:=A) (A₂:=B) w).mp read
  have save := pair
  obtain ⟨_,_,_,_,_,_,aa,bb,_,_,_,dc,nl,al⟩ := save
  have g := an_group w
  constructor
  · rintro ⟨t,l,v,tr,kl,ll,vt⟩
    obtain ⟨r,aq,_⟩ := am_total w (ad_axis w al) q
    obtain ⟨_,rr⟩ := g.reversible.toProbeSum.total r r
    have z := bracket_cancel w pin pair qa aq tr rr
    have eq := ri_half_unique w rr ll (g.cancel (an_swap w z) (an_swap w vt) am_refl)
    exact ⟨r,aq,hs_sign_scale w (hs_reverse_sign w kl)
      (am_move w am_one_left am_refl am_refl (am_rev eq)) am_one_left⟩
  rintro ⟨r,aq,rk⟩
  obtain ⟨t,tr⟩ := bracket_trace_total w aa (fun z => nl ((am_zero w dc).mpr (.inl z)))
    bb (fun z => nl ((am_zero w dc).mpr (.inr z)))
  obtain ⟨v,rr⟩ := g.reversible.toProbeSum.total r r
  exact ⟨t,r,v,tr,hs_reverse_sign w rk,rr,bracket_cancel w pin pair qa aq tr rr⟩

theorem bracket_reading (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o sign A.1 A.2 B.1 B.2 q a) :
    ∃ k, BracketSpread Q e o f sign A B k ∧
      ∀ k', BracketSpread Q e o f sign A B k' → SameRow Q k' k := by
  have law := fun k => bracket_spread (A:=A) (B:=B) (k:=k) w pin read
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ar⟩,_⟩ := (gram_read (A₁:=A) (A₂:=B) w).mp read
  obtain ⟨r,aq,_⟩ := am_total w (ad_axis w ar) q
  obtain ⟨k,rk⟩ := hs_sign_total w sign r
  refine ⟨k,(law k).mpr ⟨r,aq,rk⟩,?_⟩
  intro k' h
  obtain ⟨_,other,sk⟩ := (law k').mp h
  exact hs_sign_unique w sk rk (am_congr w other aq am_refl am_refl)

#print axioms BracketSpread
#print axioms bracket_cancel
#print axioms bracket_spread
#print axioms bracket_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
