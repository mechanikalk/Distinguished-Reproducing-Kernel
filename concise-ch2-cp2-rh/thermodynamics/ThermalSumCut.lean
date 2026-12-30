import ThermalShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- If an arbitrary upper value passes gain m+1, some even index n
    satisfies m R^n < 1. Use two copies of the same measured block.
    Its excess H satisfies R^n A < H and m H < A. -/
theorem thermal_scaled_cut (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (pv : ro_positive Q e o V)
    (sv : IntrinsicSum Q S V R) (pm : ro_positive Q e o m) (me : IntrinsicSum Q m e t)
    (bound : ∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z)
    (hit : ShellAccuracy Q e o q R S Z t) :
    ∃ k n r u, rc_count Q e o k ∧ IntrinsicSum Q k k n ∧ rpow_at Q e o R n r ∧
      am_mul Q e o m r u ∧ ro_less Q e o u e := by
  have pr := ro_rise w ps.1 pv sv
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨N,cN,test⟩ := hit
  obtain ⟨k,ne⟩ := total N e
  obtain ⟨n,kk⟩ := total k k
  have ck := rc_succ cN ne
  have cn := count_add w ck ck kk
  have nn := ro_trans w (roc_next w ne)
    (show ro_less Q e o k n from ⟨k,⟨roc_nonnegative w ck,roc_live w cN ne⟩,kk⟩)
  have rr := am_star_axis w (ro_self w pr.1)
  obtain ⟨r,_,rn,_⟩ := rpow_total w rr cn
  obtain ⟨A,sum⟩ := thermal_sum_exists w (am_star_axis w (ro_self w pq.1))
    rr (am_star_axis w (ro_self w ps.1)) cn
  obtain ⟨H,ph,ah⟩ := bound n A cn sum
  obtain ⟨i,T,U,h,Y,ci,_,twice,ry,ay,uh,nh⟩ := thermal_shift_sum w pq ps ⟨V,pv,sv⟩ rn sum sum
  obtain ⟨j,pj,uj⟩ := shell_below w uh nh (bound i T ci twice)
  have yh : ro_less Q e o Y H := ⟨j,pj,an_swap w (az_difference w uj ah ay)⟩
  have rm := am_star_axis w (ro_self w pm.1)
  obtain ⟨b,mh,_⟩ := am_total w rm H
  obtain ⟨c,th,_⟩ := am_total w (an_sum_axis w rm am_unit me) H
  have bh := ad_right w (an_group w) me mh am_one_left th
  obtain ⟨l,pl,cl⟩ := test n cn nn A H c sum ah th
  have bl := an_swap w (az_difference w cl (an_swap w ah) (an_swap w bh))
  have pa := ro_rise w (ro_times w pm ph mh).1 pl bl
  obtain ⟨v,my,_⟩ := am_total w rm Y
  have va := ro_trans w ((ro_dilate w pm my mh).mp yh) (show ro_less Q e o b A from ⟨l,pl,bl⟩)
  obtain ⟨u,mr,_⟩ := am_total w rm r
  have aa := am_star_axis w (ro_self w pa.1)
  exact ⟨k,n,r,u,ck,kk,rn,mr,(ro_dilate w pa (aq_comm w (am_compose w mr ry my) aa)
    (am_one_right w aa)).mpr va⟩

/-- A sum bounded above by Z cannot pass even the half-error test
    when repeating a block preserves or increases every term.
    No balance condition occurs in this obstruction. -/
theorem thermal_half_forces (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (pv : ro_positive Q e o V)
    (sv : IntrinsicSum Q S V R) (two : IntrinsicSum Q e e t)
    (bound : ∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z)
    (hit : ShellAccuracy Q e o q R S Z t) : ro_less Q e o R e := by
  have pr := ro_rise w ps.1 pv sv
  obtain ⟨_,_,r,u,_,_,rn,eu,ue⟩ := thermal_scaled_cut w pq ps pv sv (ro_unit w) two bound hit
  have re := ro_lt_rows w ue (am_congr w eu am_one_left am_refl am_refl) am_refl
  have fail : ¬ ¬ ro_less Q e o R e := by
    intro hot
    obtain ⟨l,el,nl⟩ := thermal_nofall w pr hot rn
    exact ro_strict w (shell_below w el nl re) am_refl
  rcases ro_total w (ro_self w pr.1) am_star_one with eq|lt|gt
  · exact False.elim (fail (fun lt => ro_strict w lt eq))
  · exact lt
  exact False.elim (fail (ro_reverse w gt))

/-- On every emitted point, the finite sums alone recover the same
    threshold as the pointwise tail comparison. The candidate upper
    value is arbitrary in the converse, including at equality. -/
theorem thermal_sum_cut (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ a b i x y q R S V t, ¬ SameRow Q a o → ¬ SameRow Q b o → K i i x →
      WeightedStep Q e o K L a b x y q R S V → IntrinsicSum Q e e t →
      (AmplitudeDecay Q e o K L a b ↔
        ∃ Z, ro_positive Q e o Z ∧
          (∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z) ∧
          ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ShellAccuracy Q e o q R S Z m) ∧
      (AmplitudeDecay Q e o K L a b ↔
        ∃ Z, (∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z) ∧
          ShellAccuracy Q e o q R S Z t) := by
  intro a b i x y q R S V t na nb ki step two
  obtain ⟨h,hx,cube⟩ := (hs_compact w).mp ((k' _ _ _).mp ki)
  have nx := (cube_positive w cube (compact_positive w hx)).2
  obtain ⟨pq,ps,pv,sv,_,cut,_⟩ := thermal_factors w k' l' na nb nx step
  have limit : AmplitudeDecay Q e o K L a b →
      ∃ Z, ro_positive Q e o Z ∧
        (∀ n A, rc_count Q e o n → ShellSum Q e o q R S n A → ro_less Q e o A Z) ∧
        ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ShellAccuracy Q e o q R S Z m := by
    intro decay
    obtain ⟨B,Z,pb,pz,bal⟩ := (thermal_resolvent w pq ps pv sv).1.mp (cut.mpr decay)
    have cold := (thermal_survival w k').2.1 i x ki
    have sums := (thermal_series w k' l' a b x y q R S V na nb nx step).2
    have conv := thermal_convergence w k' l' a b x y q R S V na nb nx step B Z pb pz bal
    exact ⟨Z,pz,fun n A cn sum => (((sums n cn).2 A sum).2 B Z pb pz bal).2.1,conv.1.mpr cold⟩
  have ct := rc_succ (count_one w) two
  have nt := roc_live w (count_one w) two
  refine ⟨⟨limit,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨Z,_,bound,hit⟩
    exact cut.mp (thermal_half_forces w pq ps pv sv two bound (hit t ct nt))
  · intro decay
    obtain ⟨Z,_,bound,hit⟩ := limit decay
    exact ⟨Z,bound,hit t ct nt⟩
  rintro ⟨Z,bound,hit⟩
  exact cut.mp (thermal_half_forces w pq ps pv sv two bound hit)

#print axioms thermal_scaled_cut
#print axioms thermal_half_forces
#print axioms thermal_sum_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
