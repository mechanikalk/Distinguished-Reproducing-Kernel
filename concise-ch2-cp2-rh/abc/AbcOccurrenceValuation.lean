import AbcOccurrencePower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n r h p j i u v : X}

/-- Write the radical as ps. The contribution for p loses the
    factor p, so its multiplicity must supply the full power pu.
    Multiplying each contribution by its own prime gives kr = kps.
    Cancelling s and p shows that u divides every multiplicity k. -/
theorem abc_occurrence_valuation (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (factor : AbcOccurrenceFactor Q e o n r h)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pj : CountMultiplicity Q e o p n j) (pi' : rpow_at Q e o p i u)
    (pu : am_mul Q e o p u v) :
    CountDvd Q e o v h ↔ CountDvd Q e o v j ∧
      ∃ x, rc_count Q e o x ∧ rpow_at Q e o x u n := by
  have hu := abc_power_count w hp.1 pi'
  have nu := abc_power_live w hp.1 hp.2.1 pi'
  have hv := count_mul w hp.1 hu pu
  have test := factor.2 v hv
  have power := abc_occurrence_power w hn nn hu nu
  have present {q : X} (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) :
      CountDvd Q e o q r :=
    (rad.2 r rad.1).mp (cd_self w rad.1) q hq.1 hq.2.1
      ((count_image_prime w hq.1 hq.2.1).mp hq) qn
  constructor
  · intro vh
    obtain ⟨s,hs,ps⟩ := present hp pn
    have nr := ((abc_radical_iff w hn nn).mp rad).2.1
    have ns : ¬ SameRow Q s o := fun so => nr ((am_zero w ps).mpr (.inr so))
    have miss := (abc_single_strip w hp hs ns ps (abc_radical_single w hn nn rad)).2
    obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
    have pv := rpow_succ pi' il pu
    have cop : CountCoprime Q e o s v := by
      intro d hd ds dv
      refine (hs_row_cases w d e).resolve_right ?_
      intro ne
      have nd : ¬ SameRow Q d o := by
        obtain ⟨_,_,mul⟩ := ds
        exact fun do' => ns ((am_zero w mul).mpr (.inl do'))
      obtain ⟨q,hq,qd⟩ := count_prime_factor w hd nd ne
      have qp := abc_prime_of_power w hq hp.1 pv (cd_trans w qd dv)
      exact miss (cd_move w (cd_trans w qd ds) (am_rev (abc_prime_equal w hp hq qp)) am_refl)
    obtain ⟨t,_,sv⟩ := cd_mul w hs hv
    have strip {a b : X} (ha : rc_count Q e o a) (prod : am_mul Q e o a s b)
        (vb : CountDvd Q e o v b) : CountDvd Q e o v a := by
      have sa := aq_comm w prod (cd_axis w hs)
      exact abc_dvd_cancel w ns sv sa (crt_product_dvd w hs hv sv cop ⟨a,ha,sa⟩ vb) hv
    have hj := tally_output w (hit_weight w p) pj
    obtain ⟨b,_,js⟩ := cd_mul w hj hs
    refine ⟨strip hj js (test.mp vh p j s b hp pj hs ps js),power.mp ?_⟩
    intro q k hq qn qk
    obtain ⟨x,hx,qx⟩ := present hq qn
    have hk := tally_output w (hit_weight w q) qk
    obtain ⟨y,_,kx⟩ := cd_mul w hk hx
    obtain ⟨a,ha,kp⟩ := cd_mul w hk hp.1
    obtain ⟨c,_,kr⟩ := cd_mul w hk rad.1
    have xr : CountDvd Q e o x r := ⟨q,hq.1,aq_comm w qx (cd_axis w hx)⟩
    have vc := cd_trans w (test.mp vh q k x y hq qk hx qx kx)
      (abc_dvd_product w (cd_self w hk) xr kx kr)
    have va := strip ha (am_compose w kp ps kr) vc
    exact abc_dvd_cancel w hp.2.1 pu (aq_comm w kp (cd_axis w hp.1)) va hu
  rintro ⟨vj,root⟩
  refine test.mpr ?_
  intro q k x y hq qk hx qx kx
  rcases count_euclid w hp hq.1 hx qx (present hp pn) with pq|px
  · have qp := abc_prime_equal w hq hp pq
    have jk := tally_unique w (hit_weight w q) (multiplicity_move w pj (am_rev qp)) qk
    exact cd_trans w (cd_move w vj am_refl jk) ⟨x,hx,kx⟩
  have rn := (rad.2 n hn).mpr (fun _ _ _ _ qn => qn)
  have qn := cd_trans w (show CountDvd Q e o q r from ⟨x,hx,qx⟩) rn
  exact abc_dvd_product w px (power.mpr root q k hq qn qk) pu (aq_comm w kx (cd_axis w hx))

#print axioms abc_occurrence_valuation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
