import BYfFar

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

variable {E₀ : Prop}

/-- For each comparison k, there is a positive a beyond which
    z T(i) stays above k a². E₀ records an actual alternative outcome. -/
def BYfRun (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (z : X) (E₀ : Prop) : Prop :=
  ∀ k, rc_count Q e o k → E₀ ∨ ∃ a b h, rc_count Q e o a ∧ ¬ SameRow Q a o ∧
    am_mul Q e o a a b ∧ am_mul Q e o k b h ∧
    ∀ i u y, rc_count Q e o i → Within Q e o a i → BOTotal Q e o F i u →
      am_mul Q e o z u y → E₀ ∨ Within Q e o h y

/-- The stronger conclusion compares with the moving square n²
    at every sufficiently late endpoint. -/
def BYfRise (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (z : X) (E₀ : Prop) : Prop :=
  ∀ k, rc_count Q e o k → E₀ ∨ ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
    ∀ n u y s t, rc_count Q e o n → Within Q e o d n → BOTotal Q e o F n u →
      am_mul Q e o z u y → am_mul Q e o n n s → am_mul Q e o k s t → E₀ ∨ Within Q e o t y

theorem byf_run (w : rw_marked Q e o f M D P)
    (rise : BYfRise Q e o F z E₀) : BYfRun Q e o F z E₀ := by
  intro k hk
  rcases rise k hk with done|⟨a,ha,na,all⟩
  · exact .inl done
  obtain ⟨b,hb,aa⟩ := cd_mul w ha ha
  obtain ⟨h,_,kh⟩ := cd_mul w hk hb
  refine .inr ⟨a,b,h,ha,na,aa,kh,?_⟩
  intro i u y hi ai total zu
  obtain ⟨s,hs,ii⟩ := cd_mul w hi hi
  obtain ⟨t,_,kt⟩ := cd_mul w hk hs
  rcases all i u y s t hi ai total zu ii kt with done|ty
  · exact .inl done
  exact .inr (within_trans w (be_mono w hk (be_both w ha hi ai aa ii) kh kt) ty)

/-- Fix one bound for all possible charges from the initial segment. -/
theorem byf_early (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (zk : IntrinsicSum Q z k o)
    (run : BYfRun Q e o F z E₀) :
    E₀ ∨ ∃ c, rc_count Q e o c ∧ ∀ n, BDsHigh Q e o F e n k c → E₀ := by
  rcases run e (count_one w) with done|⟨a,b,h,ha,_,aa,eh,low⟩
  · exact .inl done
  obtain ⟨m,hm,box⟩ : ∃ m, rc_count Q e o m ∧ Box Q e o k m := by
    rcases hk with hk|⟨m,hm,mk⟩
    · exact ⟨k,hk,be_self w hk⟩
    exact ⟨m,hm,m,hm,bo_inside w,.inr mk⟩
  obtain ⟨g,hg,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) ha
  obtain ⟨c,hc,mg⟩ := cd_mul w hm hg
  refine .inr ⟨c,hc,?_⟩
  rintro n ⟨i,_,u,x,y,hi,ni,_,_,total,ku,ci,high⟩
  rcases rc_distance w hi ha with ⟨d,hd,id'|ad⟩
  · have xc := bk_upper w (bq_box_mul w box (early i u hi ni ⟨d,hd,id'⟩ total) ku mg)
    exact (read_no_back w high (within_trans w xc
      (be_mono w hc (be_pos w hi ni) (am_one_right w (cd_axis w hc)) ci))).elim
  obtain ⟨t,zu,_⟩ := am_total w (am_star_axis w (whole_real w (whole_neg w hk (an_swap w zk)))) u
  rcases low i u t hi ⟨d,hd,ad⟩ total zu with done|⟨s,hs,ht⟩
  · exact done
  have hh := count_mul w (count_one w) (count_mul w ha ha aa) eh
  exact (read_no_back w high (within_trans w ⟨t,count_add w hh hs ht,
    an_swap w (ad_right w (an_group w) zk zu ku am_zero_left)⟩
    ⟨y,count_mul w hc hi ci,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩)).elim

#print axioms BYfRun
#print axioms BYfRise
#print axioms byf_run
#print axioms byf_early
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
