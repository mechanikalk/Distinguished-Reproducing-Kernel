import HRLink
import HRMixed
import HRCompare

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

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {Φ Ρ Ψ Ω Δ Λ Ξ Γ : ((X → X → X) × α × α) → X}

/-- One live row determined by the measured input mass. -/
def HRSlope (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (z x : X) (Φ : ((X → X → X) × α × α) → X) (m t : X) : Prop :=
  am_star Q e o z z ∧ ¬ SameRow Q x o ∧ HRPair Q e o H Φ Φ m ∧ ro_positive Q e o m ∧
    Aligned Q e t ∧ ¬ SameRow Q t o ∧ ap_value Q e o t x m ∧
    HRChange Q e o I F ι A z Φ t ∧ ¬ HRChange Q e o I F ι A z Φ o ∧
    ∀ c, HRChange Q e o I F ι A z Φ c ↔ SameRow Q c t

/-- Test arbitrary aligned sources on the same graph. A source
    returns without a jump exactly when its measured pairing vanishes. -/
def HRResponse (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (z x : X) (Φ : ((X → X → X) × α × α) → X) : Prop :=
  ∀ Δ, HKAxis Q e J Δ → ∃ m t, HRPair Q e o H Δ Φ m ∧
    Aligned Q e t ∧ ap_value Q e o t x m ∧ HRChange Q e o I F ι A z Δ t ∧
    (HRChange Q e o I F ι A z Δ o ↔ SameRow Q m o) ∧
    ∀ c, HRChange Q e o I F ι A z Δ c ↔ SameRow Q c t

theorem hr_response (w : rw_marked Q e o f M D P)
    (head : HKHead Q ι A) (drive : HRDrive Q e o I F A)
    (twin : HQTwin Q e o I F ι A J H N)
    (nq : ¬ SameRow Q q o) (star : am_star Q e o z z)
    (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ) (nx : ¬ SameRow Q x o) :
    HRResponse Q e o I F ι A J H z x Φ := by
  intro Δ axis
  have idx := twin.1
  have cover := twin.2.1
  have split := twin.2.2.1
  obtain ⟨_,_,base,_⟩ := id fixed
  have rx := (hr_aligned w base).2.1
  obtain ⟨m,mass⟩ := hr_pair_total w idx Δ Φ
  have rm := index_axis (u':=fun i => ap_value Q e o (Δ i) (Φ i))
    w idx (fun _ _ _ pair => pair.1) mass
  obtain ⟨t,rt,tx⟩ := hr_solve w rx nx rm
  have eq : ∀ c, HRChange Q e o I F ι A z Δ c ↔ SameRow Q c t := by
    intro c
    constructor
    · rintro ⟨x',y',j',Ψ,Ω,run,yo⟩
      have cx := (hr_stop w idx head split nq star fixed mass run).mp yo
      exact hr_only w rx nx (hr_aligned w run).1 rt cx tx
    intro ct
    have rc := ad_axis w (am_move w (am_one_right w rt) (am_rev ct) am_refl am_refl)
    obtain ⟨x',y',j',Ψ,Ω,run⟩ := hr_run w drive cover (am_star_axis w star) axis (am_null w) rc
    exact ⟨x',y',j',Ψ,Ω,run,(hr_stop w idx head split nq star fixed mass run).mpr
      (ap_compat w tx (am_rev ct) am_refl am_refl)⟩
  refine ⟨m,t,mass,rt,tx,(eq t).mpr am_refl,?_,eq⟩
  apply (eq o).trans
  constructor
  · intro ot
    exact ap_unique w tx (ap_compat w (ap_zero w x) ot am_refl am_refl)
  intro mo
  exact hr_only w rx nx (am_null w) rt (ap_zero w x) (ap_compat w tx am_refl am_refl mo)

theorem hr_change (w : rw_marked Q e o f M D P)
    (ready : HKReady Q e o I F ι A) (drive : HRDrive Q e o I F A)
    (twin : HQTwin Q e o I F ι A J H N)
    (nq : ¬ SameRow Q q o) (rz : Aligned Q e z)
    (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ) (nx : ¬ SameRow Q x o) :
    HRResponse Q e o I F ι A J H z x Φ ∧ ∃ m t, HRSlope Q e o I F ι A H z x Φ m t := by
  obtain ⟨a,pa⟩ := hr_pair_total w twin.1 Φ Φ
  have pos := hr_positive w ready twin.2.1 twin.1 nq fixed pa
  have head := ready.2.2.1
  have star := hr_real w twin.1 head twin.2.2.1 rz fixed pos pa
  have answer := hr_response w head drive twin nq star fixed nx
  obtain ⟨_,_,base,_⟩ := id fixed
  obtain ⟨m,t,mass,rt,tx,run,blank,eq⟩ := answer Φ (hr_axis twin.2.1 base)
  have pm := hr_positive w ready twin.2.1 twin.1 nq fixed mass
  have live : ¬ SameRow Q t o := fun to' =>
    pm.2 (ap_unique w (ap_compat w tx to' am_refl am_refl) (ap_zero w x))
  exact ⟨answer,m,t,star,nx,mass,pm,rt,live,tx,run,fun b => pm.2 (blank.mp b),eq⟩

/-- Even if the accepted graph trials have different representatives,
    their variations at the same midpoint give one and the same row. -/
theorem hr_same (w : rw_marked Q e o f M D P)
    (head : HKHead Q ι A) (twin : HQTwin Q e o I F ι A J H N)
    (nq : ¬ SameRow Q q o) (xx : SameRow Q x x')
    (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ)
    (fixed' : HRFixed Q e o I F ι A z q o x' Ψ Ω)
    (one : HRSlope Q e o I F ι A H z x Φ m t)
    (two : HRSlope Q e o I F ι A H z x' Ψ n s) :
    SameRow Q m n ∧ SameRow Q t s := by
  obtain ⟨star,nx,_,pos,rt,_,tx,⟨_,_,_,_,_,run,yo⟩,_⟩ := one
  obtain ⟨_,_,_,_,rs,_,sx,⟨_,_,_,_,_,run',yo'⟩,_⟩ := two
  obtain ⟨a,pa⟩ := hr_pair_total w twin.1 Φ Ψ
  obtain ⟨b,pb⟩ := hr_pair_total w twin.1 Ψ Φ
  have ta := (hr_stop w twin.1 head twin.2.2.1 nq star fixed' pa run).mp yo
  have sb := (hr_stop w twin.1 head twin.2.2.1 nq star fixed pb run').mp yo'
  have ma := ap_unique w (ap_compat w tx am_refl xx am_refl) ta
  have ab := hp_reverse (φ:=Φ) (ψ:=Ψ) w twin.1 pa pb
  have mb := am_star_congr w (ro_self w pos.1) ab ma
  have bn := ap_unique w (ap_compat w sb am_refl xx am_refl) sx
  obtain ⟨_,_,base,_⟩ := fixed
  exact ⟨am_trans mb bn,hr_only w (hr_aligned w base).2.1 nx rt rs tx
    (ap_compat w sb am_refl am_refl (am_rev mb))⟩

#print axioms HRSlope
#print axioms HRResponse
#print axioms hr_response
#print axioms hr_change
#print axioms hr_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
