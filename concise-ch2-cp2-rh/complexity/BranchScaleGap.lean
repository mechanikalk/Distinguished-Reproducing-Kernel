import BranchScaleBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- For each offset r take the index i three units beyond
    r. Then i+r and its successor both precede the level at i. Two
    applications of the order law give a strict gap even after the
    last parent is removed. -/
theorem branch_scale_gap (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
      ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
    ∀ t B r, IntrinsicSum Q e e t → bounded t B r →
      ∃ n, rc_count Q e o n ∧ ∀ d p, rpow_at Q e o t n d →
        rc_count Q e o p → IntrinsicSum Q p e d →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h →
          ro_less Q e o k p ∧ ro_less Q e o h p := by
  intro within tower bounded
  intro t B r two bound
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,rs⟩ := total r e
  obtain ⟨a,sa⟩ := total s e
  have hs := rc_succ bound.1 rs
  have ha := rc_succ hs sa
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨x,_,ax,_⟩ := rpow_total w ht ha
  have hx := (branch_power_cancel w two ax).1
  obtain ⟨i,m,ai,xx,im⟩ := branch_double_depth w t a x two ax
  have hi := rpow_count im
  obtain ⟨j,ij⟩ := total i r
  obtain ⟨l,il⟩ := total i s
  have hj := branch_add w hi bound.1 ij
  have jl := (rc_add_step w rs ij).mp il
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have lt := (roc_gap w hj (rc_succ hj jl)).mpr ⟨e,he,(ro_unit w).2,jl⟩
  obtain ⟨u,au⟩ := total a s
  have aa := (rc_add_step w sa au).mpr ((rc_add_step w ai (an_swap w au)).mp (an_swap w il))
  obtain ⟨v,av⟩ := total a x
  have rise := branch_scale_rise w t a x two ax
  have lm := ro_trans w ((branch_prefix_order w a x a v l ha hx ha av aa).mp rise)
    ((branch_shift w hx xx ha (an_swap w av)).mp rise)
  obtain ⟨n,_,mn,_⟩ := rpow_total w ht (branch_power_cancel w two im).1
  refine ⟨n,(branch_power_cancel w two mn).1,?_⟩
  intro d p nd hp pd k h hk hh ok
  have test := branch_scale_tower w t two
  obtain ⟨y,jy⟩ := test.1 j hj
  obtain ⟨z,lz⟩ := test.1 l (rc_succ hj jl)
  have cuts := bound.2 i n j y ⟨m,im,mn⟩ ij jy k h hk hh ok
  have yz := (test.2 j y l z jy lz).mp lt
  have zd := (test.2 l z m d lz ⟨n,mn,nd⟩).mp lm
  obtain ⟨_,_,base⟩ := jy
  obtain ⟨_,_,top⟩ := lz
  have hy := (branch_power_cancel w two base).1
  have yp : ro_less Q e o y p := by
    rcases branch_cut_successor w hp pd (branch_power_cancel w two top).1 zd with zp|zp
    · exact ro_trans w yz zp
    exact ro_lt_rows w yz am_refl zp
  have below (b : X) (cap : within y b) : ro_less Q e o b p := by
    rcases ro_total w (rc_self w cap.1) (rc_self w hy) with eq|low|high
    · exact ro_lt_rows w yp (am_rev eq) am_refl
    · exact ro_trans w low yp
    exact (cap.2 high).elim
  exact ⟨below k cuts.1,below h cuts.2⟩

#print axioms branch_scale_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
