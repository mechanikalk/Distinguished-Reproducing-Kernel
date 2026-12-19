import HWTrial
import HWCombine
import HWShare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z S T : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

theorem hw_opposite (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (nh : ¬ SameRow Q h o) :
    ∃ g j, Aligned Q e g ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      am_mul Q e o i g j ∧ am_mul Q e o j j z := by
  obtain ⟨g,hg,_⟩ := (an_group w).inverse h
  have rg := az_diff_axis w rh (am_null w) hg
  obtain ⟨j,ij,_⟩ := am_total w (turn_axis w hi) g
  have dj := ag_distrib w hg ih ij (am_zero_right w (turn_axis w hi))
  obtain ⟨a,da,_⟩ := am_total w (ad_axis w dd) j
  obtain ⟨b,jb,_⟩ := am_total w (am_closed w ij rg) j
  have za := ag_distrib w dj dd da (am_zero_right w (ad_axis w dd))
  have ab := ad_right w (an_group w) dj da jb am_zero_left
  refine ⟨g,j,rg,hg,?_,ij,am_move w jb am_refl am_refl (an_unique w ab (an_swap w za))⟩
  intro eq
  exact nh (ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp hg)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl)

/-- The coefficient fixes the total weight before either sign is
    selected. Keep both signs on precisely the same two tables. -/
def HWSigns (Q : X → X → Prop) (e o i : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (φ ρ : α → X) (z s : X) : Prop :=
  ∀ h d, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
    ∃ g j k l, IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      am_mul Q e o i g j ∧ am_mul Q e o j j z ∧
      HWShare Q e o I F R N ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) h s ∧
      HWShare Q e o I F R N ((e,φ),(l,ρ)) ((g,φ),(e,ρ)) g s ∧
      HWCombine Q e o F N ((e,φ),(k,ρ)) ((e,φ),(l,ρ)) ((e,φ),(o,ρ))

theorem hw_signs (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (copy : HNCopy Q e o K L i q W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N)
    (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ)
    (slope : HRSlope Q e o I F ι A H z x Φ m t)
    (first : HWFirst Q e o J H N ((e,Φ),(o,Ρ)) s) (ts : am_mul Q e o t s x) :
    HWSigns Q e o i J H (HKJoin ι ι A A o o) N Φ Ρ z s := by
  obtain ⟨_,nx,mass,_,_,nt,tx,_⟩ := slope
  obtain ⟨_,_,run,_⟩ := id fixed
  have probe := twin.2.2.2
  have mid := hr_mid copy.2.1.2.2.1 run
  have lift : ∀ h d, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
      ¬ SameRow Q h o ∧ ∃ k, HWShare Q e o J H (HKJoin ι ι A A o o) N
        ((e,Φ),(k,Ρ)) ((h,Φ),(e,Ρ)) h s := by
    intro h d rh ih dd
    obtain ⟨nh,k,ev⟩ := hw_trial w k' l' hi copy twin rh ih dd fixed nx
    have rk := (ho_valid ev.1.1.1).2
    have read := hw_probe (ρ:=Ρ) w twin.1 probe rk (hr_aligned w run).2.1 mid
    exact ⟨nh,k,hw_share w twin.1 probe.1 ev nh read nx
      (ht_unit_read (φ:=Φ) (ψ:=Φ) mass w am_one_left) tx ts nt⟩
  intro h d rh ih dd
  obtain ⟨nh,k,one⟩ := lift h d rh ih dd
  obtain ⟨g,j,rg,hg,diff,ig,jj⟩ := hw_opposite w hi rh ih dd nh
  obtain ⟨_,l,two⟩ := lift g j rg ig jj
  exact ⟨g,j,k,l,hg,diff,ig,jj,one,two,
    hw_combine w twin.1 probe (hr_aligned w run).2.1 mid nx hg nh one two first⟩

#print axioms hw_opposite
#print axioms HWSigns
#print axioms hw_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
