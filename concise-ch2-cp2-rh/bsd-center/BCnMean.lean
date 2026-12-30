import BCnMeanStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c l n s t u v x y z : X}

/-- If A sums the cleared reciprocal prefixes and S sums the weighted
    double totals, then (n+2) A = 2(n+2)(n+1) S + l M(n). -/
theorem bcn_mean (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n) (hn' : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (mass : BOScan Q e o (BCnPart Q e o G l) o n s)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) n a) (total : BOTotal Q e o G n x)
    (nb : IntrinsicSum Q n e b) (bc : IntrinsicSum Q b e c) (ss : IntrinsicSum Q s s t)
    (bt : am_mul Q e o b t u) (ca : am_mul Q e o c a v)
    (cu : am_mul Q e o c u y) (lx : am_mul Q e o l x z) : IntrinsicSum Q y z v := by
  have rl := cd_axis w hl
  have sums := bo_sum_data w data
  refine Or.resolve_left (mass (fun n s => (SameRow Q n o ∧ SameRow Q s o) ∨
    ∀ m a x b c t u v y z, rc_count Q e o n → SameRow Q n m →
      BOTotal Q e o (BSpSlice Q e o G l) m a → BOTotal Q e o G n x →
      IntrinsicSum Q n e b → IntrinsicSum Q b e c → IntrinsicSum Q s s t →
      am_mul Q e o b t u → am_mul Q e o c a v → am_mul Q e o c u y →
      am_mul Q e o l x z → IntrinsicSum Q y z v)
    (fun _ _ no so => .inl ⟨no,so⟩) ?_) (fun zero => hn' zero.1)
    n a x b c t u v y z hn am_refl mean total nb bc ss bt ca cu lx
  intro i n s₀ s hi ih in' step
  refine .inr ?_
  intro m a x b c t u v y z hn nm mean total nb bc ss bt ca cu lx
  have nn := roc_live w hi in'
  have rn := cd_axis w hn
  have rb := cd_axis w (rc_succ hn nb)
  obtain ⟨_,h,part,sh⟩ := step.resolve_right (fun no => no.1 (cd_zero w hn am_refl))
  obtain ⟨j,a₀,hj,prev,jm,add⟩ :=
    (bo_cases mean).resolve_left (fun zero => nn (am_trans nm zero.1))
  obtain ⟨_,r,last,ar⟩ := add.resolve_right (fun no => no.1 (cd_zero w (rc_succ hj jm) am_refl))
  have ij := rc_injective w in' jm nm
  obtain ⟨x₀,old⟩ := bo_exists w sums (rc_null am_refl) hi
  obtain ⟨p,first⟩ := sums.1 n hn nn
  have xp := bk_next w sums hi in' old first total
  obtain ⟨t₀,double⟩ := (an_group w).reversible.toProbeSum.total s₀ s₀
  obtain ⟨d,nt,_⟩ := am_total w rn t₀
  obtain ⟨Y,bd,_⟩ := am_total w rb d
  obtain ⟨W,ba,_⟩ := am_total w rb a₀
  obtain ⟨Z,lx₀,_⟩ := am_total w rl x₀
  have base : IntrinsicSum Q Y Z W := by
    rcases ih with ⟨io,so⟩ | back
    · have ao := bk_empty w (am_trans (am_rev ij) io) prev
      have to' := am_trans (am_rev ((rc_add_zero w so).mp double)) so
      have yd := (am_zero w bd).mpr (.inr ((am_zero w nt).mpr (.inr to')))
      have zo := (am_zero w lx₀).mpr (.inr (bk_empty w io old))
      exact (rc_add_zero w zo).mpr (am_trans yd (am_rev ((am_zero w ba).mpr (.inr ao))))
    exact back j a₀ x₀ n b t₀ d W Y Z hi ij prev old in' nb double nt ba bd lx₀
  obtain ⟨_,lp,_⟩ := am_total w rl p
  obtain ⟨_,na,_⟩ := am_total w rn a
  have advance := bcn_mean_change w data hl hn nm nb mean last ar first lp ba na
  have Yz := az_rotate w base (ag_distrib w xp lx₀ lp lx) advance
  obtain ⟨B,bh,_⟩ := am_total w rb h
  obtain ⟨_,cB,_⟩ := am_total w (cd_axis w (rc_succ (rc_succ hn nb) bc)) B
  have nH := bcn_mean_part w data hn part total nb bc lx bh cB
  exact bcn_mean_step w hn nn nb bc sh double ss nt bd na Yz bh cB nH bt ca cu

#print axioms bcn_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
