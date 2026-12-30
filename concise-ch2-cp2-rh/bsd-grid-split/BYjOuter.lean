import BYjSum
import BCdScale
import BSzDivCount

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

/-- Sum the prices for all primes greater than r, taking absolute
    values first. The multiplier is the common smaller square r². -/
theorem byj_outer (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s)
    (ns : am_mul Q e o n s u) (ku : am_mul Q e o k u b)
    (tally : BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n a)
    (ba : am_mul Q e o b a c)
    (abs : BOScan Q e o (BSmSize Q e o (BLAt Q e o G
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v) :
    ∃ y, am_mul Q e o z v y ∧ Box Q e o y c := by
  have hb := count_mul w hk (count_mul w hn (count_mul w hn hn nn) ns) ku
  have hz := count_mul w hr hr rr
  obtain ⟨y,zv,scan⟩ := bmd_slice_scan w hz abs
  refine ⟨y,zv,byj_sum w hb ?_ scan tally ba⟩
  rintro p x hp np ⟨l,⟨hl,t,⟨i,j,hit,obs,ij⟩,sign⟩,zl⟩
  obtain ⟨g,zt,_⟩ := am_total w (cd_axis w hz) t
  have cost : Box Q e o g b ∧ (¬ CountPrime Q e o p → SameRow Q g o) := by
    rcases hit with ⟨⟨prime,large⟩,ie⟩|⟨_,io⟩
    · obtain ⟨d,hd,order⟩ := rc_distance w hr hp
      have rp := order.resolve_right (fun pr => large ⟨d,hd,pr⟩)
      obtain ⟨m,_,pp⟩ := cd_mul w hp hp
      have tj := am_congr w ij am_one_left ie am_refl
      exact ⟨byj_cost w data hk linear hn hp np hz pp (be_both w hr hp ⟨d,hd,rp⟩ rr pp)
        obs (am_move w zt am_refl tj am_refl) nn ns ku,fun no => (no prime).elim⟩
    have go := (am_zero w zt).mpr (.inr ((am_zero w ij).mpr (.inl io)))
    exact ⟨⟨o,rc_null am_refl,⟨b,hb,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,.inl go⟩,
      fun _ => go⟩
  rcases sign with tl|lt
  · have gx := am_congr w zt zl am_refl tl
    exact ⟨bo_box w gx cost.1,fun no => am_trans (am_rev gx) (cost.2 no)⟩
  have xg := ag_distrib w lt zl zt (am_zero_right w (cd_axis w hz))
  exact ⟨be_neg w (an_swap w xg) cost.1,fun no => (rc_add_zero w (cost.2 no)).mp xg⟩

#print axioms byj_outer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
