import HVReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d h i q x z : X} {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}

/-- The blank jump makes the given trial stationary against every closed
    test. Retain its two tables when lifting it to the determined family. -/
theorem hw_trial (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (copy : HNCopy Q e o K L i q W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ) (nx : ¬ SameRow Q x o) :
    ¬ SameRow Q h o ∧ ∃ k, HMEigen Q e o H (HKJoin ι ι A A o o) (HMCore Q e o H (HKJoin ι ι A A o o) N)
      h ((e,Φ),(k,Ρ)) ((h,Φ),(e,Ρ)) := by
  obtain ⟨y,j,run,ending⟩ := fixed
  have built := hq_built w copy twin
  have head := copy.2.1.2.2.1
  have field := hr_field w head twin.2.2.1 run
  have mem := (built.1.1.2.2.1 _ _ _ _ field.1).2 o ending.1
  have axis := hr_axis twin.2.1 run
  have live : ¬ SameRow Q (Φ (HKRight ι ι)) o :=
    fun zero => nx (am_trans (am_rev (hr_mid head run)) zero)
  have fit := built.1.2.2.2 d z dd
  obtain ⟨μ,C,E,atμ,rμ,one,two,rep⟩ := fit.1 Φ Ρ mem axis
  have closed : StationaryForm Q o (JoinForm Q C E) := by
    intro t val
    obtain ⟨Ψ,Ω,test,terms⟩ := (rep t).mp val
    obtain ⟨s,value,blank⟩ := hr_closed w field test am_refl
    obtain ⟨a,m,b,rs,xy,zm,ab⟩ := hr_strip w twin.1 value
    obtain ⟨a',m',b',rs',xy',zm',ab'⟩ := hp_mixed (ρ:=Ρ) (φ:=Φ) (σ:=Ω) (ψ:=Ψ)
      w k' l' dd twin.1 terms
    have bb := am_congr w zm zm' am_refl (hr_pair_same w twin.1 xy xy')
    have ts := (an_group w).single ab'
      ((ag_rows w (hr_pair_same w twin.1 rs rs') bb am_refl).mp ab)
    exact am_trans ts (ap_unique w blank (ap_zero w _))
  have mode : JoinedMode Q e o (W d) :=
    ⟨μ,o,C,E,rμ,am_null w,fun zero => live (am_trans atμ zero),am_refl,one,two,closed⟩
  have trial := (hk_stationary w k' l' twin.1 dd mem
    ⟨HKRight ι ι,built.1.2.1,live⟩ rep).mp closed
  obtain ⟨a,hh,_⟩ := am_total w rh h
  obtain ⟨r,ar,_⟩ := (an_group w).inverse a
  obtain ⟨_,en,ii⟩ := id hi
  have rz := am_congr w (aq_quad w ii hh ih ih (sign_mul w en ar)) dd am_refl am_refl
  have az := (ag_rows w am_refl rz am_refl).mp ar
  obtain ⟨k,_,ev⟩ := hn_recover w k' l' hi built dd hh az mode axis trial
  exact ⟨hn_nonzero w k' l' hi copy.1 ih dd mode,k,ev⟩

#print axioms hw_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
