import BYnSign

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

def BYnBand (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (k r b m : X) : Prop :=
  ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → Within Q e o n m →
    BOTotal Q e o G n x → BEBox Q e o k r n x

/-- A finite scan either pays every charge in the interval or gives
    one actual witness. No decision procedure for the witness is needed. -/
theorem byn_scan (w : rw_marked Q e o f M D P) {E₀ : Prop}
    (data : BOData Q e o G) (hb : rc_count Q e o b) (hm : rc_count Q e o m)
    (step : ∀ a n x, rc_count Q e o a → IntrinsicSum Q a e n → Within Q e o b n →
      Within Q e o n m → BYnBand Q e o G k r b a → BOTotal Q e o G n x →
      BEBox Q e o k r n x ∨ E₀) :
    BYnBand Q e o G k r b m ∨ E₀ := by
  have out := bo_sum_data w (bo_sum_data w data)
  refine rc_induct hm (fun a => Within Q e o a m → BYnBand Q e o G k r b a ∨ E₀)
    ?_ ?_ (bo_inside w)
  · intro a ao _
    refine .inl ?_
    rintro n _ hn nn _ ⟨d,hd,nd⟩ _
    exact (nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ao).mp nd)).1).elim
  intro a n ha ih an nm
  have hn := rc_succ ha an
  have nn := roc_live w ha an
  rcases ih (within_trans w ⟨e,count_one w,an⟩ nm) with first|hit
  · obtain ⟨x,obs⟩ := out.1 n hn nn
    rcases bds_bound w (.inl hb) hn with nb|bn
    · exact .inl (fun i _ _ _ bi inn _ => (read_no_back w nb (within_trans w bi inn)).elim)
    rcases step a n x ha an bn nm first obs with ⟨u,v,y,kx,sq,rv,box⟩|hit
    · refine .inl ?_
      intro i z hi ni bi inn read
      rcases hs_row_cases w i n with eq|ne
      · have xz := out.2.2 n i x z hn nn (am_rev eq) obs read
        exact ⟨u,v,y,am_move w kx am_refl xz am_refl,
          am_move w sq (am_rev eq) (am_rev eq) am_refl,rv,box⟩
      exact first i z hi ni bi (bqh_back w an inn ne) read
    exact .inr hit
  exact .inr hit

#print axioms BYnBand
#print axioms byn_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
