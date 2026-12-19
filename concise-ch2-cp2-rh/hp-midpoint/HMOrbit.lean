import HKReturn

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

/-- Retain every successor of the initial test. -/
def HMOrbit (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N Y : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∀ D₀ : (X × (α → X)) × (X × (α → X)) → Prop, D₀ N →
    (∀ U V, D₀ U → HOAction Q e o F R U V → D₀ V) → D₀ Y

theorem hm_step (one : HMOrbit Q e o F R N U) (uv : HOAction Q e o F R U V) :
    HMOrbit Q e o F R N V :=
  fun D₀ initial next => next _ _ (one D₀ initial next) uv

theorem hm_seen (seed : HOSpace Q e o F R N) (one : HMOrbit Q e o F R N U) :
    HOSpace Q e o F R U :=
  one (HOSpace Q e o F R) seed (fun _ _ _ uv => uv.2.1)

def HMRead (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (a : X)
    (U V Y : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∀ b c, HTPair Q e o F U Y b → HTPair Q e o F V Y c → am_mul Q e o a b c

/-- A determined test preserves every proportionality seen throughout
    the original observations. -/
def HMCore (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N Z : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSpace Q e o F R Z ∧
    ∀ a U V, HOSpace Q e o F R U → HOSpace Q e o F R V →
      (∀ Y, HMOrbit Q e o F R N Y → HMRead Q e o F a U V Y) → HMRead Q e o F a U V Z

theorem hm_seed_core (seed : HOSpace Q e o F R N) : HMCore Q e o F R N N :=
  ⟨seed,fun _ _ _ _ _ all => all _ (fun _ start _ => start)⟩

theorem hm_shift (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ub : HOAction Q e o F R U B₀) (vc : HOAction Q e o F R V C₀)
    (yz : HOAction Q e o F R Y Z) :
    HMRead Q e o F a B₀ C₀ Y ↔ HMRead Q e o F a U V Z := by
  have first := (hk_symmetry w idx ub).2.2 _ _ yz
  have second := (hk_symmetry w idx vc).2.2 _ _ yz
  constructor
  · intro read b c uz vz
    obtain ⟨x,by'⟩ := ht_pair_total w idx (ho_valid ub.2.1) (ho_valid yz.1)
    obtain ⟨y,cy⟩ := ht_pair_total w idx (ho_valid vc.2.1) (ho_valid yz.1)
    exact am_move w (read _ _ by' cy) am_refl (first _ _ by' uz) (second _ _ cy vz)
  intro read b c by' cy
  obtain ⟨x,uz⟩ := ht_pair_total w idx (ho_valid ub.1) (ho_valid yz.2.1)
  obtain ⟨y,vz⟩ := ht_pair_total w idx (ho_valid vc.1) (ho_valid yz.2.1)
  exact am_move w (read _ _ uz vz) am_refl (am_rev (first _ _ by' uz)) (am_rev (second _ _ cy vz))

theorem hm_stable (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (one : HMCore Q e o F R N U)
    (uv : HOAction Q e o F R U V) : HMCore Q e o F R N V := by
  refine ⟨uv.2.1,?_⟩
  intro a Y Z ry rz tests
  obtain ⟨B,yb⟩ := total Y ry
  obtain ⟨C,zc⟩ := total Z rz
  apply (hm_shift w idx yb zc uv).mp
  refine one.2 a B C yb.2.1 zc.2.1 ?_
  intro W₀ orbit
  obtain ⟨W₁,go⟩ := total _ (hm_seen seed orbit)
  exact (hm_shift w idx yb zc go).mpr (tests W₁ (hm_step orbit go))

theorem hm_invariant (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) :
    ∀ U, HMCore Q e o F R N U → HOSpace Q e o F R U ∧
      ∃ V, HOAction Q e o F R U V ∧ HMCore Q e o F R N V := by
  intro U one
  obtain ⟨V,uv⟩ := total U one.1
  exact ⟨one.1,V,uv,hm_stable w idx total seed one uv⟩

#print axioms HMOrbit
#print axioms hm_step
#print axioms hm_seen
#print axioms HMRead
#print axioms HMCore
#print axioms hm_seed_core
#print axioms hm_shift
#print axioms hm_stable
#print axioms hm_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
