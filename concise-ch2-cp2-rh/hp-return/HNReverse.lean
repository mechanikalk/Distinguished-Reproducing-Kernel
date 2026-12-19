import HMReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p : X}
variable {α β : Type} {ι : α} {κ : β} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A C : X → X → (α → X) → (α → X) → Prop}
variable {B E : X → X → (β → X) → (β → X) → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}
variable {S₀ : ((X → X → X) × α × β) → Prop}

/-- The reverse cell reads its outgoing coefficient directly from
    the response. Its incoming coefficient also uses the reverse table. -/
def HNCell (Q : X → X → Prop) (e o p t k : X) (ρ χ : X → X) : Prop :=
  (∃ a, am_mul Q e o p (ρ e) a ∧ IntrinsicSum Q a (χ e) t) ∧ SameRow Q (ρ e) k

/-- Keep the two boundary coefficients of the reverse comparison
    as data of the same relation that supplies the reverse table. -/
def HNDual (Q : X → X → Prop) (e o : X) {α : Type} (ι : α)
    (F : (α → X → Prop) → X → Prop)
    (A C : X → X → (α → X) → (α → X) → Prop) : Prop :=
  ∀ ρ : α → X, ∃ h k, ∀ v t, IntrinsicSum Q h v t →
    ∃ χ : α → X, SameRow Q (χ ι) v ∧ C t k ρ χ ∧ ∀ x y φ σ, A x y φ σ →
      ∀ a b r s g, HTRead Q e o F (e,ρ) (e,σ) a → HTRead Q e o F (e,χ) (e,φ) b →
      ap_value Q e o t x r → ap_value Q e o k y s →
      IntrinsicSum Q a r g → IntrinsicSum Q b s g

theorem hn_dual_cell (w : rw_marked Q e o f M D P) (rp : Aligned Q e p) :
    HNDual Q e o e (HKOne Q e o) (HKCell Q e o p) (HNCell Q e o p) := by
  intro ρ
  obtain ⟨h,pk,_⟩ := am_total w rp (ρ e)
  refine ⟨h,ρ e,?_⟩
  intro v t hv
  refine ⟨fun _ => v,am_refl,⟨⟨h,pk,hv⟩,am_refl⟩,?_⟩
  rintro x y φ σ ⟨row,r,u,pr,rx,add⟩ a b m n g first second tx ky total
  have ka := hk_dual_entry w first am_one_left
  have vx := ap_compat w (hk_dual_entry w second am_one_left) am_refl row am_refl
  obtain ⟨c,hx,_⟩ := ap_total w h x
  have ku := (adjoint_pairing w pr pk rx).mp hx
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,cb⟩ := plus c b
  obtain ⟨_,ca⟩ := plus c a
  have cm := (ag_rows w am_refl am_refl (ap_unique w (ap_add w hx vx hv cb) tx)).mp cb
  have cn := (ag_rows w am_refl am_refl (ap_unique w (ah_add_right w ku ka add ca) ky)).mp ca
  exact az_rotate w (an_swap w cm) cn (an_swap w total)

/-- The common coefficient j both joins the reverse tables and
    cancels the two interior readings. -/
theorem hn_dual_join (w : rw_marked Q e o f M D P) (split : HKSplit Q ι κ F G H)
    (one : HNDual Q e o ι F A C) (two : HNDual Q e o κ G B E) :
    HNDual Q e o (HKLeft κ ι) H (HKJoin ι κ A B) (HKJoin ι κ C E) := by
  intro ρ
  obtain ⟨h,j,left⟩ := one (fun i => ρ (HKLeft κ i))
  obtain ⟨l,k,right⟩ := two (fun i => ρ (HKRight ι i))
  obtain ⟨z,lz⟩ := (an_group w).reversible.onto l j
  obtain ⟨ψ,_,high,second⟩ := right z j lz
  refine ⟨h,k,?_⟩
  intro v t hv
  obtain ⟨χ,head,low,first⟩ := left v t hv
  refine ⟨HKPut χ ψ,head,⟨j,low,high⟩,?_⟩
  rintro x y Φ Ρ ⟨μ,one',two'⟩ a b r s g read test tx ky total
  obtain ⟨a₁,a₂,lo,hi,aa⟩ := hk_dual_split w split read
  obtain ⟨b₁,b₂,lo',hi',bb⟩ := hk_dual_split w split test
  obtain ⟨u,ju,_⟩ := ap_total w j μ
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,ar⟩ := plus a₁ r
  obtain ⟨n,au⟩ := plus a₂ u
  have bu := first x μ _ _ one' a₁ b₁ r u m lo lo' tx ju ar
  have bs := second μ y _ _ two' a₂ b₂ u s n hi hi' ju ky au
  have am := az_rotate w (an_swap w aa) ar total
  exact defect_assoc w bb bs (az_rotate w bu (an_swap w au) (an_swap w am))

/-- A blank initial entry supplies the same adjoint reading while
    retaining both boundary coefficients of the reverse relation. -/
theorem hn_reverse (w : rw_marked Q e o f M D P) (dual : HNDual Q e o ι F A C)
    (ρ : α → X) :
    ∃ t k χ, SameRow Q (χ ι) o ∧ C t k ρ χ ∧ HTBack Q e o F (A o o) (e,ρ) (e,χ) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨h,k,all⟩ := dual ρ
  obtain ⟨χ,head,rev,read⟩ := all o h (zero h).2
  refine ⟨h,k,χ,head,rev,am_unit,am_unit,?_⟩
  intro φ σ mem b a test val
  exact (rc_add_zero w am_refl).mp (read o o φ σ mem a b o o a val test
    (weak_zero w h) (weak_zero w k) (zero a).2)

/-- One multiplier and one final index describe both external
    coefficients for every member of the reverse relation. -/
def HNPorts (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop) (ι : α)
    (C : X → X → (α → X) → (α → X) → Prop) : Prop :=
  ∃ p j, Aligned Q e p ∧ I j ∧ ∀ t k ρ χ, C t k ρ χ →
    (∃ a, am_mul Q e o p (ρ ι) a ∧ IntrinsicSum Q a (χ ι) t) ∧ SameRow Q (ρ j) k

theorem hn_ports_cell (_w : rw_marked Q e o f M D P) (rp : Aligned Q e p) :
    HNPorts Q e o (fun j => False ∨ j = e) e (HNCell Q e o p) :=
  ⟨p,e,rp,.inr rfl,fun _ _ _ _ mem => mem⟩

theorem hn_ports_join (cover : HKCover I J ι κ S₀)
    (one : HNPorts Q e o I ι C) (two : HNPorts Q e o J κ E) :
    HNPorts Q e o S₀ (HKLeft κ ι) (HKJoin ι κ C E) := by
  obtain ⟨p,_,rp,_,first⟩ := one
  obtain ⟨_,j,_,hj,last⟩ := two
  refine ⟨p,HKRight ι j,rp,(cover _).mpr (.inr ⟨j,hj,rfl⟩),?_⟩
  rintro t k ρ χ ⟨u,low,high⟩
  exact ⟨(first t u _ _ low).1,(last u k _ _ high).2⟩

#print axioms HNCell
#print axioms HNDual
#print axioms hn_dual_cell
#print axioms hn_dual_join
#print axioms hn_reverse
#print axioms HNPorts
#print axioms hn_ports_cell
#print axioms hn_ports_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
