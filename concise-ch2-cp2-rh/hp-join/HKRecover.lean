import HKEigen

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

variable {U V Y Z : (X × (α → X)) × (X × (α → X))}

variable {ν : α}

/-- Visibility on the measured scalar axis. The state has no prescribed
    normalization, discrepancy table or value for the second slot. -/
def HKVisible (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop) (ν : α)
    (U : (X × (α → X)) × (X × (α → X))) : Prop :=
  (∀ j, I j → ∀ x, am_mul Q e o U.1.1 (U.1.2 j) x → Aligned Q e x) ∧
  ¬ am_mul Q e o U.1.1 (U.1.2 ν) o

/-- Use the original trial to normalize the first slot. The actual
    response is forced by uniqueness on the observed space. -/
theorem hk_normal (w : rw_marked Q e o f M D P)
    (ready : HKReady Q e o I F ι A) (mid : I ν) (vis : HKVisible Q e o I ν U)
    (ev : HKEigen Q e o F (A o o) h U V) :
    ∃ φ ρ, A o o φ ρ ∧ HKAxis Q e I φ ∧ ¬ SameRow Q (φ ν) o ∧
      HTEigen Q e o F (A o o) h ((e,φ),U.2) ((h,φ),(e,ρ)) := by
  have idx := ready.1
  obtain ⟨_,_,head,fill,spike,_⟩ := id ready
  have seen := ev.1.1.1
  obtain ⟨φ,ρ,mem,all,forth⟩ := hk_supply (Z:=U.1) w idx fill seen.1 (hk_start w idx head spike seen)
  have live : ¬ SameRow Q (φ ν) o :=
    fun blank => vis.2 (am_move w (all ν mid) am_refl am_refl blank)
  have orig := ht_original (R:=A o o) w idx mem
  have alt : HOAction Q e o F (A o o) U (V.1,(e,ρ)) :=
    ⟨ev.1.1,⟨ev.1.2.1.1,(ho_ends w idx orig).2⟩,forth,ev.1.2.2.2⟩
  have resp := (hk_unique w idx (hk_total w ready) ev.1 alt).2
  obtain ⟨full,_,real⟩ := hk_full w idx ev
  have rh := am_star_axis w real
  obtain ⟨a,ha,_⟩ := am_total w rh U.1.1
  obtain ⟨b,hb,_⟩ := am_total w rh U.2.1
  have coord := (hk_vector w idx ev ha hb).1
  have same : HKSame Q e o I V ((h,φ),(e,ρ)) := by
    refine ⟨?_,resp⟩
    intro j hj x y vx hy
    exact coord j hj _ _ vx (am_compose w ha (all j hj) hy)
  have inrow : HKSame Q e o I U ((e,φ),U.2) := by
    refine ⟨?_,fun _ _ _ _ a b => am_congr w a b am_refl am_refl⟩
    intro j hj x y ux ey
    exact am_trans (am_congr w ux (all j hj) am_refl am_refl)
      (am_congr w am_one_left ey am_refl am_refl)
  have back := (hk_replace w idx full.1 ⟨rh,am_unit⟩ same).2
  refine ⟨φ,ρ,mem,fun j hj => vis.1 j hj _ (all j hj),live,⟨orig,back⟩,
    ht_live (B:=U.2) w idx ⟨ν,mid,live⟩ back.1,?_⟩
  intro Y ry x y sy ty
  obtain ⟨u,uy⟩ := ht_pair_total w idx (ho_valid ev.1.1) ry
  obtain ⟨v,vy⟩ := ht_pair_total w idx (ho_valid ev.1.2.1) ry
  exact am_move w (full.2.2 Y ry _ _ uy vy) am_refl
    (hk_pair_change w idx inrow uy sy) (hk_pair_change w idx same vy ty)

theorem hk_observe (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (mem : R φ ρ) (axis : HKAxis Q e I φ) (live : ¬ SameRow Q (φ ν) o)
    (ev : HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ))) :
    HKVisible Q e o I ν ((e,φ),(k,ρ)) ∧
    HKEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) := by
  refine ⟨⟨?_,?_⟩,ho_retain w idx mem ev,ev.2.1,fun _ space => ev.2.2 _ (ho_valid space)⟩
  · exact fun j hj _ ex => hk_aligned w (axis j hj) (am_congr w am_one_left ex am_refl am_refl)
  exact fun zero => live (am_congr w am_one_left zero am_refl am_refl)

#print axioms HKVisible
#print axioms hk_normal
#print axioms hk_observe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
