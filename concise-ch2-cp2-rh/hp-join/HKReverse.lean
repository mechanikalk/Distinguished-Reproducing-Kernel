import HKJoin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b k p : X}
variable {α β : Type} {ι : α} {κ : β}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}

/-- A weighted response test gives two boundary coefficients h and k.
    Adding v to h permits the first entry of the reverse table to be v.
    For every trial the two sides then read the same total
    ⟨D,ρ⟩ + ⟨h+v,x⟩ = ⟨χ,φ⟩ + ⟨k,y⟩. -/
def HKDual (Q : X → X → Prop) (e o : X) {α : Type} (ι : α)
    (F : (α → X → Prop) → X → Prop)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  ∀ D : X × (α → X), Aligned Q e D.1 → ∃ h k, ∀ v t, IntrinsicSum Q h v t →
    ∃ χ : α → X, SameRow Q (χ ι) v ∧ ∀ x y φ ρ, A x y φ ρ →
      ∀ a b r s g, HTRead Q e o F D (e,ρ) a → HTRead Q e o F (e,χ) (e,φ) b →
      ap_value Q e o t x r → ap_value Q e o k y s →
      IntrinsicSum Q a r g → IntrinsicSum Q b s g

theorem hk_dual_entry (w : rw_marked Q e o f M D P)
    {C : X × (X → X)} {ρ : X → X}
    (read : HTRead Q e o (HKOne Q e o) C (e,ρ) a)
    (ck : am_mul Q e o C.1 (C.2 e) k) : ap_value Q e o k (ρ e) a := by
  obtain ⟨_,_,prev,last,add⟩ := hk_split w read
  exact ap_compat w (last k (ρ e) ck am_one_left) am_refl am_refl
    ((rc_add_zero w (hk_empty w prev)).mp (an_swap w add))

/-- For one edge k is the weighted entry itself and h is its product
    by the multiplier. Moving that multiplier across the pairing
    recovers exactly the term used in the discrepancy. -/
theorem hk_dual_cell (w : rw_marked Q e o f M D P) (rp : Aligned Q e p) :
    HKDual Q e o e (HKOne Q e o) (HKCell Q e o p) := by
  intro C rc
  obtain ⟨k,ck,_⟩ := am_total w rc (C.2 e)
  obtain ⟨h,pk,_⟩ := am_total w rp k
  refine ⟨h,k,?_⟩
  intro v t hv
  refine ⟨fun _ => v,am_refl,?_⟩
  rintro x y φ ρ ⟨row,r,u,pr,rx,add⟩ a b m n g first second tx ky total
  have ka := hk_dual_entry w first ck
  have vx := ap_compat w (hk_dual_entry w second am_one_left) am_refl row am_refl
  obtain ⟨c,hx,_⟩ := ap_total w h x
  have ku := (adjoint_pairing w pr pk rx).mp hx
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,cb⟩ := plus c b
  obtain ⟨_,ca⟩ := plus c a
  have cm := (ag_rows w am_refl am_refl (ap_unique w (ap_add w hx vx hv cb) tx)).mp cb
  have cn := (ag_rows w am_refl am_refl (ap_unique w (ah_add_right w ku ka add ca) ky)).mp ca
  exact az_rotate w (an_swap w cm) cn (an_swap w total)

/-- The same scalar weight acts on both pieces of a split reading. -/
theorem hk_dual_split (w : rw_marked Q e o f M D P) (split : HKSplit Q ι κ F G H)
    {C : X × (((X → X → X) × α × β) → X)} {Φ : ((X → X → X) × α × β) → X}
    (read : HTRead Q e o H C (e,Φ) a) :
    ∃ b c, HTRead Q e o F (C.1,fun i => C.2 (HKLeft κ i)) (e,fun i => Φ (HKLeft κ i)) b ∧
      HTRead Q e o G (C.1,fun j => C.2 (HKRight ι j)) (e,fun j => Φ (HKRight ι j)) c ∧
      IntrinsicSum Q b c a := by
  obtain ⟨m,d,k,sum,ed,cd,km⟩ := read
  obtain ⟨x,y,one,two,xy⟩ := (split _ m).mp sum
  obtain ⟨b,kx,_⟩ := am_total w (ad_axis w km) x
  obtain ⟨c,ky,_⟩ := am_total w (ad_axis w km) y
  exact ⟨b,c,⟨x,d,k,one,ed,cd,kx⟩,⟨y,d,k,two,ed,cd,ky⟩,ag_distrib w xy kx ky km⟩

/-- Set the incoming coefficient on the second piece to the outgoing
    one on the first. Both comparisons then use the same pairing at
    the join, for every value the trial can take there. -/
theorem hk_dual_join (w : rw_marked Q e o f M D P) (split : HKSplit Q ι κ F G H)
    (one : HKDual Q e o ι F A) (two : HKDual Q e o κ G B) :
    HKDual Q e o (HKLeft κ ι) H (HKJoin ι κ A B) := by
  intro C rc
  obtain ⟨h,j,left⟩ := one (C.1,fun i => C.2 (HKLeft κ i)) rc
  obtain ⟨l,k,right⟩ := two (C.1,fun i => C.2 (HKRight ι i)) rc
  obtain ⟨z,lz⟩ := (an_group w).reversible.onto l j
  obtain ⟨ψ,_,second⟩ := right z j lz
  refine ⟨h,k,?_⟩
  intro v t hv
  obtain ⟨χ,head,first⟩ := left v t hv
  refine ⟨HKPut χ ψ,head,?_⟩
  rintro x y Φ Ρ ⟨μ,low,high⟩ a b r s g read test tx ky total
  obtain ⟨a₁,a₂,lo,hi,aa⟩ := hk_dual_split w split read
  obtain ⟨b₁,b₂,lo',hi',bb⟩ := hk_dual_split w split test
  obtain ⟨u,ju,_⟩ := ap_total w j μ
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,ar⟩ := plus a₁ r
  obtain ⟨n,au⟩ := plus a₂ u
  have bu := first x μ _ _ low a₁ b₁ r u m lo lo' tx ju ar
  have bs := second μ y _ _ high a₂ b₂ u s n hi hi' ju ky au
  have am := az_rotate w (an_swap w aa) ar total
  exact defect_assoc w bb bs (az_rotate w bu (an_swap w au) (an_swap w am))

/-- With both ends blank all boundary readings vanish. The reverse
    table can itself start at the blank, even for a weighted test. -/
theorem hk_back (w : rw_marked Q e o f M D P) (dual : HKDual Q e o ι F A)
    {B : X × (α → X)} (rb : Aligned Q e B.1) :
    ∃ χ, SameRow Q (χ ι) o ∧ HTBack Q e o F (A o o) B (e,χ) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨h,k,all⟩ := dual B rb
  obtain ⟨χ,head,read⟩ := all o h (zero h).2
  refine ⟨χ,head,rb,am_unit,?_⟩
  intro φ ρ mem b a test val
  exact (rc_add_zero w am_refl).mp (read o o φ ρ mem a b o o a val test
    (weak_zero w h) (weak_zero w k) (zero a).2)

#print axioms HKDual
#print axioms hk_dual_entry
#print axioms hk_dual_cell
#print axioms hk_dual_split
#print axioms hk_dual_join
#print axioms hk_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
