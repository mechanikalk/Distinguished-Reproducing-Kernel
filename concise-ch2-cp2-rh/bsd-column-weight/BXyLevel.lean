import BSpTailStack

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

/-- One level of the existing BAUnbounded test, including
    every later endpoint and every permitted clearing. -/
def BXyLevel (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (k : X) : Prop :=
  ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → Within Q e o b n →
      (∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o n l) ∧
      ∀ l, rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
        (∃ v, BOScan Q e o (BACharge Q e o F l) o n v) ∧
        ∀ u v, am_mul Q e o k l u → BOScan Q e o (BACharge Q e o F l) o n v →
          Within Q e o u v


/-- Stack half units while retaining the same alternative.
    The induction never has to decide that alternative. -/
theorem bxy_stack (w : rw_marked Q e o f M D P)
    {D₀ : Prop} (hm : rc_count Q e o m)
    (blocks : ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      (∃ n, BAInterval Q e o F m b n) ∨ D₀)
    (hk : rc_count Q e o k) :
    (∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
      ∀ l v x y, rc_count Q e o l → BOScan Q e o (BACharge Q e o F l) o n v →
        am_mul Q e o k l x → am_mul Q e o m v y → Within Q e o x y) ∨ D₀ := by
  refine rc_induct hk (fun j => (∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
    ∀ l v x y, rc_count Q e o l → BOScan Q e o (BACharge Q e o F l) o n v →
      am_mul Q e o j l x → am_mul Q e o m v y → Within Q e o x y) ∨ D₀) ?_ ?_
  · intro j jo
    refine .inl ⟨e,count_one w,am_one_live w,?_⟩
    intro l v x y _ scan jl mv
    exact ⟨y,count_mul w hm (ba_count w scan) mv,
      an_swap w ((rc_add_zero w ((am_zero w jl).mpr (.inl jo))).mpr am_refl)⟩
  intro i j hi prev ij
  rcases prev with ⟨b,hb,nb,ih⟩|bad
  case inr => exact .inr bad
  rcases blocks b hb nb with ⟨n,hn,⟨d,hd,_,bd⟩,step⟩|bad
  case inr => exact .inr bad
  have nz : ¬ SameRow Q n o := fun no => nb (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hd) ((ag_rows w am_refl am_refl no).mp bd)).1
  refine .inl ⟨n,hn,nz,?_⟩
  intro l v x y hl scan jl mv
  obtain ⟨a,r,c,old,_,ar,mr,lc⟩ := step l v hl scan
  obtain ⟨p,_,il⟩ := cd_mul w hi hl
  obtain ⟨q,_,ma⟩ := cd_mul w hm (ba_count w old)
  obtain ⟨s,hs,ps⟩ := ih l a p q hl old il ma
  obtain ⟨t,ht,lt'⟩ := lc
  obtain ⟨z,st⟩ := (an_group w).reversible.toProbeSum.total s t
  exact ⟨z,count_add w hs ht st,bp_grid w ps lt' (ag_distrib w ar ma mr mv)
    (ad_right w (an_group w) ij il am_one_left jl) st⟩


theorem bxy_late (w : rw_marked Q e o f M D P)
    {D₀ : Prop} (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (blocks : ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      (∃ n, BAInterval Q e o F m b n) ∨ D₀) (hk : rc_count Q e o k) :
    BXyLevel Q e o F k ∨ D₀ := by
  obtain ⟨j,hj,mk⟩ := cd_mul w hm hk
  rcases bxy_stack w hm blocks hj with ⟨b,hb,_,lower⟩|bad
  case inr => exact .inr bad
  refine .inl ⟨b,hb,?_⟩
  intro n hn bn
  refine ⟨count_common_multiple w hn,?_⟩
  intro l hl _ cover
  refine ⟨ba_supply w data hn hl cover,?_⟩
  intro u v kl scan
  obtain ⟨a,old,av⟩ := bsp_tail_prefix w data hb bn scan
  obtain ⟨x,_,jl⟩ := cd_mul w hj hl
  obtain ⟨y,_,ma⟩ := cd_mul w hm (ba_count w old)
  exact within_trans w (be_order w hm nm (count_mul w hk hl kl) (ba_count w old)
    (bhc_assoc w mk kl jl) ma (lower l a x y hl old jl ma)) av

#print axioms BXyLevel
#print axioms bxy_stack
#print axioms bxy_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
