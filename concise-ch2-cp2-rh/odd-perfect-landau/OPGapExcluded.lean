import OPGapSix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For y=6L² any positive gap u has u²−1 outside the divisors
    of L. If u=1 then 2y would be a square. Otherwise u²−1
    would be a positive square immediately before another square. -/
theorem op_gap_excluded (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (six : IntrinsicSum Q t t i)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (ll : am_mul Q e o l l r) (ir : am_mul Q e o i r y)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hv : rc_count Q e o v)
    (hk : rc_count Q e o k) (ku : IntrinsicSum Q k u a) (av : IntrinsicSum Q a v y)
    (state : OPGapState Q e o u v k) (uu : am_mul Q e o u u x)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e x) :
    (¬ SameRow Q h o) ∧ ¬ CountDvd Q e o h l := by
  have law := an_group w
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hi := count_add w ht ht six
  have hr := count_mul w hl hl ll
  have hy := count_mul w hi hr ir
  have ha := count_add w hk hu ku
  obtain ⟨b,_,aa⟩ := cd_mul w ha ha
  obtain ⟨c,_,uy⟩ := cd_mul w hu hy
  obtain ⟨g,cc⟩ := law.reversible.toProbeSum.total c c
  have bh := op_gap_balance w hu hv hk ku av state uu he aa uy cc
  have nh : ¬ SameRow Q h o := by
    intro ho
    have ex := (rc_add_zero w ho).mp (an_swap w he)
    have ue := (factor_one w hu hu (am_move w uu am_refl am_refl (am_rev ex))).1
    have cy := am_congr w uy am_one_left ue am_refl
    have yb := (ag_rows w cy cy (am_rev ((rc_add_zero w ho).mp bh))).mp cc
    exact op_gap_six w two three six hl nl ll ir yb ha aa
  refine ⟨nh,?_⟩
  intro div
  obtain ⟨j,_,hj⟩ := cd_mul w hh hh
  have jr := op_pair_dvd w hh hl div div hj ll
  have jy := cd_trans w jr ⟨i,hi,aq_comm w ir (cd_axis w hr)⟩
  have jc := cd_trans w jy ⟨u,hu,aq_comm w uy (cd_axis w hy)⟩
  have eu : Smaller Q e o e u := by
    obtain ⟨z,hz,ze⟩ := (rc_cases hu).resolve_left nu
    have nz : ¬ SameRow Q z o := by
      intro zo
      have ue := am_rev ((rc_add_zero w zo).mp (an_swap w ze))
      have xe := am_congr w uu am_one_left ue ue
      exact nh (rc_injective w he (law.reversible.toProbeSum.zero (ra_origin w) e).1 xe)
    exact ⟨z,hz,nz,an_swap w ze⟩
  exact op_gap_nonsquare w hu eu uu hh he (op_gap_local w hh nh ha aa bh hj (cd_add w jc jc cc))

/-- If L covers through m², the first gap exceeds m. -/
theorem op_gap_above (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (six : IntrinsicSum Q t t i)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (ll : am_mul Q e o l l r) (ir : am_mul Q e o i r y)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m s)
    (all : ∀ h, rc_count Q e o h → (¬ SameRow Q h o) → Within Q e o h s → CountDvd Q e o h l)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hv : rc_count Q e o v)
    (hk : rc_count Q e o k) (ku : IntrinsicSum Q k u a) (av : IntrinsicSum Q a v y)
    (state : OPGapState Q e o u v k) : Smaller Q e o m u := by
  obtain ⟨x,hx,uu⟩ := cd_mul w hu hu
  obtain ⟨h,hh,he⟩ := (rc_cases hx).resolve_left (aq_live w uu nu nu)
  obtain ⟨nh,miss⟩ := op_gap_excluded w two three six hl nl ll ir hu nu hv hk ku av state uu hh he
  obtain ⟨g,_,um⟩ := cd_mul w hu hm
  apply (op_bound w hu hm).resolve_left
  intro low
  exact miss (all h hh nh (within_trans w ⟨e,count_one w,he⟩
    (within_trans w (op_within_mul w hu low uu um)
      (op_within_mul w hm low (aq_comm w um (cd_axis w hm)) mm))))

#print axioms op_gap_excluded
#print axioms op_gap_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
