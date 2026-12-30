import BCnGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f k : X}

/-- Beyond k times a bound for the finite prefix, every magnified
    total through n fits n². Their sum therefore fits n³. -/
theorem bcn_sum (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ n s t z x y, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → am_mul Q e o n n s → am_mul Q e o n s t →
      IntrinsicSum Q t t z → BOScan Q e o (BOTotal Q e o G) o n x →
      am_mul Q e o k x y → Box Q e o y z := by
  obtain ⟨a,ha,late⟩ := thin k hk nk
  have totals : BOData Q e o (BOTotal Q e o G) := bo_sum_data w (bo_sum_data w data)
  obtain ⟨c,hc,early⟩ := bds_finite w totals ha
  obtain ⟨b,hb,kc⟩ := cd_mul w hk hc
  refine ⟨b,hb,?_⟩
  intro n s t z x y hn nn bn sq ns tt scan kx
  have hs := count_mul w hn hn sq
  have ht := count_mul w hn hs ns
  have bs := within_trans w bn (be_mono w hn (be_pos w hn nn) (am_one_right w (cd_axis w hn)) sq)
  have small : ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      BOTotal Q e o G i u → am_mul Q e o k u v → Box Q e o v s := by
    intro i u v hi ni lim hit ku
    obtain ⟨j,hj,ij|aj⟩ := rc_distance w hi ha
    · exact be_extent w bs (bq_box_mul w (be_self w hk) (early i u hi ni ⟨j,hj,ij⟩ hit) ku kc)
    obtain ⟨l,_,ii⟩ := cd_mul w hi hi
    exact be_extent w (be_both w hi hn lim ii sq) (late i u v l hi ni ⟨j,hj,aj⟩ hit ku ii)
  have ak := cd_axis w hk
  refine be_extent w (show Within Q e o t z from ⟨t,ht,tt⟩) ?_
  refine scan (fun i u => ∀ v r, Within Q e o i n → am_mul Q e o k u v →
      am_mul Q e o i s r → Box Q e o v r) ?_ ?_ y t (bo_inside w) kx ns
  · intro i u io uo v r _ ku is'
    have vo := (am_zero w ku).mpr (.inr uo)
    have ro := (am_zero w is').mpr (.inl io)
    exact ⟨o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ro)⟩,.inl vo⟩
  intro i j u U hi prev ij step v r jn kU js
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨_,q,hit,uq⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨l,ku,_⟩ := am_total w ak u
  obtain ⟨m,kq,_⟩ := am_total w ak q
  obtain ⟨h,_,is'⟩ := cd_mul w hi hs
  have before := prev l h (within_trans w ⟨e,count_one w,ij⟩ jn) ku is'
  exact be_plus w before (small j q m hj nj jn hit kq)
    (ag_distrib w uq ku kq kU) (ad_right w (an_group w) ij is' am_one_left js)

#print axioms bcn_sum

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
