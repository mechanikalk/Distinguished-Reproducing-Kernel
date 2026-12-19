import HVPort
import HVSequence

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

variable {U V H G Y Z J R₀ R₁ : X}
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

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {C₀ : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Both simultaneous readings are available on the same graph at
    all aligned shifts. The supplier fixes the graph before the shift. -/
def HVCopy (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop) : Prop :=
  HNCopy Q e o K L i q W I F ι A B ∧ HRDrive Q e o I F A ∧
    ∀ z, Aligned Q e z → ∀ u h v g U H V G, C z z u h v g U H V G →
      HVPort Q e o I F A z q u h v g U H V G

theorem hv_copy (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (seq : HVSequence Q e o i q C₀) :
    (q = e ∧ C₀ = HVId e o) ∨
    ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HVCopy Q e o K L i q C₀ W I F ι A B := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  refine seq (fun q C => (q = e ∧ C = HVId e o) ∨
    ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HVCopy Q e o K L i q C W I F ι A B) (.inl ⟨rfl,rfl⟩) ?_
  intro a C p b n prev hp pa pn
  have rp := ad_axis w pa
  have np := hp.2.1
  right
  rcases prev with ⟨ae,rfl⟩|⟨T,α,I,F,ι,A,B,⟨old,ready,seed,needle,keep,fit,dual,ports,tracks⟩,drive,pair⟩
  · subst a
    have cov := (residual_prime_iff w hi eq (unit_one w hi).1 (am_one_live w)).mpr ⟨p,hp,pa⟩
    refine ⟨fun d x y E => E = WeakEdge Q e o K L d p x y,X,_,_,e,HKCell Q e o p,HNCell Q e o p,
      ⟨fun _ base _ => base p b cov pa,hk_ready_cell w rp,hm_seed_cell w,hm_needle_cell w,
      hm_keep_cell w rp,fun _ _ dd => hk_cell_fit w k' l' dd rp,hn_dual_cell w rp,hn_ports_cell w rp,?_⟩,
      hr_drive_cell w rp np,?_⟩
    · intro γ Λ δ step
      exact ⟨HNMove Q e o Λ δ p,hn_order_start cov pa,hn_move_law w step rp,hn_reach_cell w step rp np⟩
    rintro z rz _ _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,one,two⟩
    exact hv_first w pn np pa rz one two
  obtain ⟨ga,na⟩ := string_mark w hi (hk_at old o)
  have cov := (residual_prime_iff w hi eq ga na).mpr ⟨p,hp,pa⟩
  have base := hk_ready_cell w rp
  obtain ⟨S,H₀,sum,cover,split⟩ := hk_index w ready.1 base.1 ready.2.1 base.2.1
  refine ⟨fun d => AppendEdge Q e o K L d p (T d),_,S,H₀,HKLeft e ι,
    HKJoin ι e A (HKCell Q e o p),HKJoin ι e B (HNCell Q e o p),
    ⟨fun U first next => next a T p b (old U first next) cov pa,
    hk_ready_join w ready base sum cover split,hm_seed_join w base.1 cover split seed,
    hm_needle_join w ready.1 base.1 cover split needle (hm_needle_cell w),
    hm_keep_join w cover (hk_cell_head w) base.2.1 keep (hm_keep_cell w rp),?_,
    hn_dual_join w split dual (hn_dual_cell w rp),hn_ports_join cover ports (hn_ports_cell w rp),?_⟩,
    hr_drive_join w cover split drive (hr_drive_cell w rp np),?_⟩
  · intro d z dd
    exact hk_append w cover split base.2.1 (hk_cell_head w) (fit d z dd)
      (hk_cell_fit w k' l' dd rp)
  · intro γ Λ δ step
    obtain ⟨R,order,law,reach⟩ := tracks γ Λ δ step
    exact ⟨_,hn_order_append order cov pa,hn_then_law law (hn_move_law w step rp),
      hn_reach_join w cover (hk_cell_head w) base.2.1 ports reach (hn_reach_cell w step rp np)⟩
  rintro z rz _ _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,_,_,val,one,two⟩
  exact hv_more w cover split pn np pa (gaussian_axis w ga) rz
    (pair _ rz _ _ _ _ _ _ _ _ val) one two

#print axioms HVCopy
#print axioms hv_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
