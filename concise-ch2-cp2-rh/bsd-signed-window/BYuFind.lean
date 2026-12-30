import BYuFilter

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

/-- A finite search between two cutoffs returns the bound or an
    actual contrary signed reading inside the requested interval. -/
theorem byu_find (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ha : rc_count Q e o a) (hk : rc_count Q e o k) (hN : rc_count Q e o N) :
    BYuWindow Q e o F a N k ∨
    ∃ n x r v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o a n ∧ Within Q e o n N ∧
      BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o x v := by
  have out := bo_sum_data w (bo_sum_data w data)
  refine rc_induct hN (fun b => BYuWindow Q e o F a b k ∨
    ∃ n x r v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o a n ∧ Within Q e o n b ∧
      BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o x v) ?_ ?_
  · intro b bo
    refine .inl ?_
    rintro n _ hn nn _ ⟨d,hd,nd⟩ _
    exact (nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl bo).mp nd)).1).elim
  intro i j hi prev ij
  rcases prev with ok|⟨n,x,r,v,hn,nn,an',ni,read,sq,kr,bad⟩
  · have hj := rc_succ hi ij
    have nj := roc_live w hi ij
    rcases bds_bound w (.inl ha) hj with early|aj
    · exact .inl fun _ _ _ _ an' nj _ => (read_no_back w early (within_trans w an' nj)).elim
    obtain ⟨u,ju⟩ := out.1 j hj nj
    obtain ⟨r,hr,jj⟩ := cd_mul w hj hj
    obtain ⟨v,hv,kr⟩ := cd_mul w hk hr
    rcases bhw_box w (out.2.1 j u hj nj ju) hv with fit|bad
    · refine .inl ?_
      intro n x hn nn an' le read
      rcases hs_row_cases w n j with eq|ne
      · exact ⟨x,r,v,am_one_left,am_move w jj (am_rev eq) (am_rev eq) am_refl,kr,
          bo_box w (out.2.2 j n u x hj nj (am_rev eq) ju read) fit⟩
      exact ok n x hn nn an' (bqh_back w ij le ne) read
    exact .inr ⟨j,u,r,v,hj,nj,aj,bo_inside w,ju,jj,kr,bad⟩
  exact .inr ⟨n,x,r,v,hn,nn,an',within_trans w ni ⟨e,count_one w,ij⟩,read,sq,kr,bad⟩

#print axioms byu_find
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
