import HMProbe
import HMOrbit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {D₁ : X × (α → X)}

def HMAxis (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (D₁ : X × (α → X)) : Prop :=
  ∀ j, I j → ∀ x, am_mul Q e o D₁.1 (D₁.2 j) x → Aligned Q e x

/-- A scalar table misses an arbitrary transverse test. -/
theorem hm_transverse (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (axis : HMAxis Q e o I D₁) (perp : ∀ j, I j → ap_value Q e o (φ j) e o)
    (read : HTRead Q e o F D₁ (e,φ) t) : SameRow Q t o := by
  have rd := (hk_weights w read).1
  refine idx (fun J G => HMAxis Q e o J D₁ → (∀ j, J j → ap_value Q e o (φ j) e o) →
    ∀ t, HTRead Q e o G D₁ (e,φ) t → SameRow Q t o) ?_ ?_ axis perp t read
  · exact fun _ _ _ h => hk_empty w h
  intro J G j ih _ along across t val
  obtain ⟨a,b,earlier,one,ab⟩ := hk_split w val
  have ao := ih (fun i hi => along i (.inl hi)) (fun i hi => across i (.inl hi)) _ earlier
  obtain ⟨x,dx,_⟩ := am_total w rd (D₁.2 j)
  have rx := along j (.inr rfl) x dx
  have zero := ap_linear w (ap_swap w (across j (.inr rfl)) am_star_zero)
    (am_one_right w rx) (am_zero_right w rx)
  have bo := ap_unique w (one x (φ j) dx am_one_left) zero
  exact am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao

/-- Conversely the first position is blank. At any other position a
    single transverse reading and the scalar projection separate rows. -/
theorem hm_axis (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (needle : HMNeedle Q e o I F ι)
    (seen : HOSeen Q e o F (fun φ => ∃ ρ, A o o φ ρ) D₁)
    (miss : ∀ φ : α → X, SameRow Q (φ ι) o → (∀ i, I i → ap_value Q e o (φ i) e o) →
      ∀ t, HTRead Q e o F D₁ (e,φ) t → SameRow Q t o) : HMAxis Q e o I D₁ := by
  obtain ⟨idx,_,head,fill,spike,_⟩ := ready
  intro j hj x dx
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  obtain ⟨φ,perp,first,test⟩ := needle j hj b (ap_swap w fr.2.2.2 am_star_zero)
  rcases first with eq|blank
  · cases eq
    exact hk_aligned w (am_null w) (am_congr w (hk_start w idx head spike seen) dx am_refl am_refl)
  obtain ⟨t,read⟩ := ht_read_total (A:=D₁) (B:=(e,φ)) w idx seen.1 am_unit
  obtain ⟨s,other⟩ := ht_read_total (A:=(e,φ)) (B:=D₁) w idx am_unit seen.1
  have so := (aq_star_zero w (ht_read_star w idx read other)).mpr (miss φ blank perp _ read)
  obtain ⟨m,c,k,sum,dc,ek,km⟩ := other
  have bx := ho_weight w (test D₁.2 m sum) am_one_left dx dc ek km
  have xb := ap_swap w (ap_compat w bx am_refl am_refl so) am_star_zero
  obtain ⟨a,xe,_⟩ := ap_total w x e
  have ab := ap_linear w fr.2.2.2 (am_one_right w xe.1) (am_zero_right w xe.1)
  exact hk_aligned w xe.1 (frame_separates w fr (ap_scalar w xe.1) xe ab xb)

/-- A scalar input gives scalar discrepancies. Reverse comparison
    against every transverse trial forces the other slot too. -/
theorem hm_both_axes (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (needle : HMNeedle Q e o I F ι) (keep : HMKeep Q e o I A)
    (act : HOAction Q e o F (A o o) U V)
    (axes : HMAxis Q e o I U.1 ∧ HMAxis Q e o I U.2) :
    HMAxis Q e o I V.1 ∧ HMAxis Q e o I V.2 := by
  obtain ⟨idx,_,head,fill,spike,_⟩ := id ready
  constructor
  · refine hm_axis w ready needle act.2.1.1 ?_
    intro φ blank across t read
    obtain ⟨ψ,σ,mem,all⟩ := fill φ e o o am_unit (am_move w am_one_left am_refl am_refl blank)
    have same : ∀ j, I j → SameRow Q (φ j) (ψ j) :=
      fun j hj => am_congr w am_one_left (all j hj) am_refl am_refl
    have perp := (keep _ _ _ _ mem).2 (ap_zero w e)
      (fun j hj => ap_compat w (across j hj) (same j hj) am_refl am_refl)
    obtain ⟨c,val⟩ := ht_read_total (A:=V.1) (B:=(e,ψ)) w idx act.2.1.1.1 am_unit
    obtain ⟨d,out⟩ := ht_read_total (A:=U.2) (B:=(e,σ)) w idx act.1.2.1 am_unit
    have co := am_trans (act.2.2.2.2.2 ψ σ mem _ _ val out) (hm_transverse w idx axes.2 perp out)
    obtain ⟨b,test⟩ := ht_read_total (A:=(e,φ)) (B:=V.1) w idx am_unit act.2.1.1.1
    obtain ⟨a,trial⟩ := ht_read_total (A:=(e,ψ)) (B:=V.1) w idx am_unit act.2.1.1.1
    have ao := (aq_star_zero w (ht_read_star w idx val trial)).mpr co
    have ba := hk_read_change (A:=(e,φ)) (B:=(e,ψ)) w idx
      (fun j hj _ _ a b => am_congr w a b am_refl (same j hj)) test trial
    exact (aq_star_zero w (ht_read_star w idx test read)).mpr (am_trans ba ao)
  obtain ⟨φ,ρ,mem,all,forth⟩ := hk_supply (Z:=U.1) w idx fill act.1.1.1
    (hk_start w idx head spike act.1.1)
  have axis := (keep _ _ _ _ mem).1 (am_null w) (fun j hj => axes.1 j hj _ (all j hj))
  have alt : HOAction Q e o F (A o o) U (V.1,(e,ρ)) :=
    ⟨act.1,⟨act.2.1.1,(ho_ends w idx forth).2⟩,forth,act.2.2.2⟩
  have resp := (hk_unique w idx (hk_total w ready) alt act).2
  exact fun j hj x vx => hk_aligned w (axis j hj) (resp j hj _ _ am_one_left vx)

#print axioms HMAxis
#print axioms hm_transverse
#print axioms hm_axis
#print axioms hm_both_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
