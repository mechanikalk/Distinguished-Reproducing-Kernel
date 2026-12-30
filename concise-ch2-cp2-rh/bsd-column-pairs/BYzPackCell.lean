import BYzLinear
import BYzMixTally

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A partial scan with label t cannot have more hits than the full
    row for t. The full row also includes zero when it carries t. -/
theorem byz_pack_cap (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (map : BCvRange Q e o p R)
    (cap : ∀ (C : X → Prop) t u j, rc_count Q e o t → Smaller Q e o t p →
      BCvRow Q e o p C (fun x => R x t) → CountRead Q e o C p u j → Within Q e o u k)
    (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (piece : ∀ i, BQSeen Q e o C p i → BCvStep Q e o p R i t)
    (read : CountRead Q e o C p u j) : Within Q e o u k := by
  obtain ⟨_,full⟩ := bcv_full w hp.1
  have labels := bcv_steps (C:=fun _ => SameRow Q e e) w map
  have decide : ∀ i, BQSeen Q e o (fun _ => SameRow Q e e) p i →
      BCvStep Q e o p R i t ∨ ¬ BCvStep Q e o p R i t := by
    intro i seen
    obtain ⟨⟨v,_,_,iv⟩,single,move⟩ := labels i seen
    rcases hs_row_cases w v t with vt|diff
    · exact .inl (move v t iv vt)
    exact .inr (fun it => diff (single v t iv it))
  obtain ⟨v,r,_,_,left,_⟩ := bqp_partition w decide full
  have vk := cap (fun i => SameRow Q e e ∧ BCvStep Q e o p R i t) t v r ht tp
    (bcv_row w map ht tp (fun _ _ _ _ => ⟨fun h => h,fun h => h⟩)) left
  refine within_trans w (bcv_inject (R:=SameRow Q) w read left ?_ ?_) vk
  · intro i seen
    obtain ⟨_,_,x,xi,xt⟩ := piece i seen
    exact ⟨i,seen.1,seen.2.1,seen.2.2.1,fun _ ij =>
      ⟨am_refl,ht,tp,x,(ag_rows w am_refl am_refl ij).mp xi,xt⟩,am_refl⟩
  exact fun _ _ _ _ _ _ ix jy xy => am_trans ix (am_trans xy (am_rev jy))

/-- Each positive source with label t costs a. If the label has
    another weight, its entire source scan must be empty. -/
theorem byz_pack_cell (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (map : BCvRange Q e o p R)
    (cap : ∀ (C : X → Prop) t u j, rc_count Q e o t → Smaller Q e o t p →
      BCvRow Q e o p C (fun x => R x t) → CountRead Q e o C p u j → Within Q e o u k)
    (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (ha : rc_count Q e o a) (hk : rc_count Q e o k) (hv : rc_count Q e o v)
    (law : ∀ x, rc_count Q e o x → Smaller Q e o x p → ¬ SameRow Q x o → R x t →
      SameRow Q a v)
    (piece : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i p →
      (C i ↔ (SameRow Q e e ∧ ¬ SameRow Q i e) ∧ BCvStep Q e o p R i t))
    (read : CountRead Q e o C p u j)
    (ua : am_mul Q e o u a b) (kv : am_mul Q e o k v c) : Within Q e o b c := by
  rcases hs_row_cases w a v with av|diff
  · have uk := byz_pack_cap w hp map cap ht tp
      (fun i h => ((piece i h.1 h.2.1 h.2.2.1).mp h.2.2.2).2) read
    exact be_mono w ha uk (aq_comm w ua (cd_axis w ha))
      (aq_comm w (am_move w kv am_refl (am_rev av) am_refl) (cd_axis w ha))
  have uo : SameRow Q u o := by
    refine bqp_empty w read ?_
    rintro i ⟨hi,ni,ip,hit⟩
    obtain ⟨⟨_,ne⟩,_,_,x,xi,xt⟩ := (piece i hi ni ip).mp hit
    have nx : ¬ SameRow Q x o := fun xo => ne (am_rev
      ((rc_add_zero w xo).mp (an_swap w xi)))
    exact diff (law x (byz_before w hi ni xi)
      (bh_up w ⟨e,count_one w,am_one_live w,xi⟩ ip) nx xt)
  have bo := (am_zero w ua).mpr (.inl uo)
  exact ⟨c,count_mul w hk hv kv,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩

#print axioms byz_pack_cap
#print axioms byz_pack_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
