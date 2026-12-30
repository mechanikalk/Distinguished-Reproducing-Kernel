import BXqBudget
import BHwWide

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

/-- A failed finite bound gives a specific offending endpoint by
    inspection of that prefix. -/
theorem bxq_find (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hN : rc_count Q e o N) :
    BXqBudget Q e o F N k ∨
    ∃ n x r v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o n N ∧
      BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o x v := by
  have out := bo_sum_data w (bo_sum_data w data)
  refine rc_induct hN (fun b => BXqBudget Q e o F b k ∨
    ∃ n x r v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o n b ∧
      BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o x v) ?_ ?_
  · intro b bo
    refine .inl ?_
    rintro n _ hn nn ⟨d,hd,nd⟩ _
    exact (nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl bo).mp nd)).1).elim
  intro i j hi prev ij
  rcases prev with ok|⟨n,x,r,v,hn,nn,ni,read,sq,kr,bad⟩
  · have hj := rc_succ hi ij
    have nj := roc_live w hi ij
    obtain ⟨u,ju⟩ := out.1 j hj nj
    obtain ⟨r,hr,jj⟩ := cd_mul w hj hj
    obtain ⟨v,hv,kr⟩ := cd_mul w hk hr
    rcases bhw_box w (out.2.1 j u hj nj ju) hv with fit|bad
    · refine .inl ?_
      intro n x hn nn le read
      rcases hs_row_cases w n j with eq|ne
      · exact ⟨x,r,v,am_one_left,am_move w jj (am_rev eq) (am_rev eq) am_refl,kr,
          bo_box w (out.2.2 j n u x hj nj (am_rev eq) ju read) fit⟩
      exact ok n x hn nn (bqh_back w ij le ne) read
    exact .inr ⟨j,u,r,v,hj,nj,bo_inside w,ju,jj,kr,bad⟩
  exact .inr ⟨n,x,r,v,hn,nn,within_trans w ni ⟨e,count_one w,ij⟩,read,sq,kr,bad⟩

/-- Pad the coefficient of the square once for the finite initial
    segment. Exceeding the padded bound forces a later violation. -/
theorem bxq_pad (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (ha : rc_count Q e o a) :
    ∃ c, rc_count Q e o c ∧ ∀ N, rc_count Q e o N → ¬ BXqBudget Q e o F N c →
      ∃ n x r v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o a n ∧ Within Q e o n N ∧
        BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o x v := by
  obtain ⟨d,hd,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) ha
  obtain ⟨c,kd⟩ := (an_group w).reversible.toProbeSum.total k d
  have hc := count_add w hk hd kd
  refine ⟨c,hc,?_⟩
  intro N hN fail
  obtain ⟨n,x,r,z,hn,nn,nN,read,sq,cr,bad⟩ := (bxq_find w data hc hN).resolve_left fail
  have hr := count_mul w hn hn sq
  have cz := be_mono w hc (be_pos w hr (aq_live w sq nn nn)) (am_one_right w (cd_axis w hc)) cr
  obtain ⟨v,_,kr⟩ := cd_mul w hk hr
  have vz := be_mono w hr ⟨d,hd,kd⟩ (aq_comm w kr (cd_axis w hr)) (aq_comm w cr (cd_axis w hr))
  refine ⟨n,x,r,v,hn,nn,?_,nN,read,sq,kr,fun small => bad (be_extent w vz small)⟩
  rcases rc_distance w ha hn with ⟨u,hu,au|nu⟩
  · exact ⟨u,hu,au⟩
  exact (bad (be_extent w (within_trans w ⟨k,hk,an_swap w kd⟩ cz)
    (early n x hn nn ⟨u,hu,nu⟩ read))).elim

#print axioms bxq_find
#print axioms bxq_pad
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
