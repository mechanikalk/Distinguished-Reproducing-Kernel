import HZReturn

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
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Require the step factor only on the successive outputs of the
    given seed. The observer need not lie in the family they determine. -/
def HASignal (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (h : X) (B : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSpace Q e o F R B ∧ ∀ Y Z, HMOrbit Q e o F R N Y → HOAction Q e o F R Y Z →
    ∀ x y, HTPair Q e o F B Y x → HTPair Q e o F B Z y → am_mul Q e o h x y

theorem ha_signal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (core : HMCore Q e o F R N B) (scale : ∀ Y, HTValid Q e Y → HMRead Q e o F a U B Y) :
    HASignal Q e o F R N h B := by
  refine ⟨core.1,?_⟩
  intro Y Z _ step x y by' bz
  have ru := ho_valid ev.1.1.1
  have ry := ho_valid step.1
  have rz := ho_valid step.2.1
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨_,uz⟩ := ht_pair_total w idx ru rz
  exact packet_commute w (scale Y ry _ _ uy by')
    (hm_signal w idx (hm_full w idx ev) step uy uz) (scale Z rz _ _ uz bz)

/-- Prescribe only the initial reading. Construct the observer using
    the two weights of a single old mode. -/
theorem ha_find (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (rx : Aligned Q e x) :
    ∃ B, HMCore Q e o F R N B ∧ HASignal Q e o F R N h B ∧ HTPair Q e o F B N x := by
  have ru := ho_valid ev.1.1.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru (ho_valid seed)
  obtain ⟨a,ax⟩ := ap_divide w (ht_pair_axis w idx un) rx (hm_detect w idx ev un)
  obtain ⟨b,ab,_⟩ := am_total w (ad_axis w ax) U.1.1
  obtain ⟨c,ac,_⟩ := am_total w (ad_axis w ax) U.2.1
  let B := ((b,U.1.2),(c,U.2.2))
  have rb : HTValid Q e B := ⟨am_closed w ab ru.1,am_closed w ac ru.2⟩
  have scale : ∀ Y, HTValid Q e Y → HMRead Q e o F a U B Y :=
    fun _ _ _ _ uy by' => hk_scale w idx ab ac uy by'
  have core := hy_keep w idx ev.1.1 rb scale
  obtain ⟨_,bn⟩ := ht_pair_total w idx rb (ho_valid seed)
  exact ⟨B,core,ha_signal w idx ev core scale,
    hw_rows w bn (am_congr w (scale _ (ho_valid seed) _ _ un bn) ax am_refl am_refl)⟩

/-- Every alternative gives the same proportionality throughout
    the old determined family. Nothing is required off that family. -/
theorem ha_force (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (read : HASignal Q e o F R N h B) :
    ∃ a, ∀ Y, HMCore Q e o F R N Y → HMRead Q e o F a U B Y := by
  have ru := ho_valid ev.1.1.1
  have rb := ho_valid read.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru (ho_valid seed)
  obtain ⟨_,bn⟩ := ht_pair_total w idx rb (ho_valid seed)
  obtain ⟨a,ax⟩ := ap_divide w (ht_pair_axis w idx un) (ht_pair_axis w idx bn)
    (hm_detect w idx ev un)
  have paths : ∀ Y, HMOrbit Q e o F R N Y → HMRead Q e o F a U B Y := by
    intro Y orbit
    refine (orbit (fun Y => HMOrbit Q e o F R N Y ∧ HMRead Q e o F a U B Y)
      ⟨fun _ start _ => start,?_⟩ ?_).2
    · exact fun _ _ up bp => am_move w ax am_refl
        (hm_pair_single w idx un up) (hm_pair_single w idx bn bp)
    rintro W Z ⟨path,prev⟩ step
    refine ⟨hm_step path step,?_⟩
    intro x y uz bz
    obtain ⟨_,uw⟩ := ht_pair_total w idx ru (ho_valid step.1)
    obtain ⟨_,bw⟩ := ht_pair_total w idx rb (ho_valid step.1)
    exact packet_commute w (hm_signal w idx (hm_full w idx ev) step uw uz)
      (prev _ _ uw bw) (read.2 W Z path step _ _ bw bz)
  exact ⟨a,fun _ core => core.2 a U B ev.1.1.1 read.1 paths⟩

#print axioms HASignal
#print axioms ha_signal
#print axioms ha_find
#print axioms ha_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
