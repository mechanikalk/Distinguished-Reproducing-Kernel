import CountReturn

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

/-- The intersection of all proper immediate images containing n.
    Restrict the ambient rows to counts, including for an empty family. -/
def AbcRadical (Q : X → X → Prop) (e o n r : X) : Prop :=
  rc_count Q e o r ∧ ∀ t, rc_count Q e o t →
    (CountDvd Q e o r t ↔ ∀ p, rc_count Q e o p → (¬ SameRow Q p o) →
      CountCover Q e o p → CountDvd Q e o p n → CountDvd Q e o p t)

/-- An independent measurement. Each prime is counted just once
    when its image contains n. -/
def AbcIndicator (Q : X → X → Prop) (e o n r : X) : Prop :=
  rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ ∀ p, CountPrime Q e o p →
    (CountDvd Q e o p n → CountMultiplicity Q e o p r e) ∧
    ((¬ CountDvd Q e o p n) → CountMultiplicity Q e o p r o)

theorem abc_prime_equal (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hq : CountPrime Q e o q) (dp : CountDvd Q e o q p) : SameRow Q p q := by
  obtain ⟨a,ha,qa⟩ := dp
  have ae := (hp.2.2.2 q a hq.1 ha qa).resolve_left hq.2.2.1
  exact am_congr w qa (am_one_right w (cd_axis w hq.1)) am_refl ae

theorem abc_indicator_exists (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ r, AbcIndicator Q e o n r := by
  refine count_prime_induction w hn nn (fun a => ∃ r, AbcIndicator Q e o a r) ?_ ?_
  · intro a ae
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro p hp
    refine ⟨?_,fun _ => tally_start am_refl am_refl⟩
    rintro ⟨k,hk,pk⟩
    exact (hp.2.2.1 (factor_one w hp.1 hk (am_move w pk am_refl am_refl ae)).1).elim
  rintro p a b hp ha _ ⟨r,hr,nr,old⟩ pa
  have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
  rcases cd_decide w hp.1 ha with seen|fresh
  · refine ⟨r,hr,nr,?_⟩
    intro q hq
    refine ⟨fun hit => (old q hq).1 ?_,fun miss => (old q hq).2
      (fun qa => miss (cd_trans w qa ab))⟩
    rcases count_euclid w hq hp.1 ha pa hit with qp|qa
    · exact cd_trans w qp seen
    exact qa
  obtain ⟨s,hs,pr⟩ := cd_mul w hp.1 hr
  refine ⟨s,hs,aq_live w pr hp.2.1 nr,?_⟩
  intro q hq
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  rcases hs_row_cases w p q with pq|different
  · have miss : ¬ CountDvd Q e o q a := fun h => fresh (cd_move w h (am_rev pq) am_refl)
    have hit : PrimeHit Q e o q p e := .inl ⟨pq,am_refl⟩
    exact ⟨fun _ => tally_push w hp hit ((old q hq).2 miss) pr (zero e).1,
      fun no => (no ⟨a,ha,am_move w pa pq am_refl am_refl⟩).elim⟩
  have hit : PrimeHit Q e o q p o := .inr ⟨different,am_refl⟩
  refine ⟨?_,fun no => tally_push w hp hit ((old q hq).2
    (fun qa => no (cd_trans w qa ab))) pr (zero o).2⟩
  intro qb
  have qa := (count_euclid w hq hp.1 ha pa qb).resolve_left
    (fun qp => different (abc_prime_equal w hp hq qp))
  exact tally_push w hp hit ((old q hq).1 qa) pr (zero e).2

theorem abc_indicator_radical (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hit : AbcIndicator Q e o n r) :
    AbcRadical Q e o n r := by
  refine ⟨hit.1,?_⟩
  intro t ht
  constructor
  · intro rt p hp np cover pn
    have prime := (count_image_prime w hp np).mpr cover
    exact cd_trans w ((multiplicity_support w prime
      ((hit.2.2 p prime).1 pn)).mpr (am_one_live w)) rt
  intro all
  rcases hs_row_cases w t o with to'|nt
  · exact cd_zero w hit.1 to'
  refine (multiplicity_order w hit.1 hit.2.1 ht nt).mpr ?_
  intro p j k hp tj tk
  have hk := tally_output w (hit_weight w p) tk
  rcases cd_decide w hp.1 hn with pn|no
  · have je := tally_unique w (hit_weight w p) tj ((hit.2.2 p hp).1 pn)
    have nk := (multiplicity_support w hp tk).mp
      (all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pn)
    obtain ⟨a,ha,ak⟩ := (rc_cases hk).resolve_left nk
    exact ⟨a,ha,(ag_rows w je am_refl am_refl).mpr (an_swap w ak)⟩
  have jo := tally_unique w (hit_weight w p) tj ((hit.2.2 p hp).2 no)
  exact ⟨k,hk,(ag_rows w jo am_refl am_refl).mpr
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1⟩

theorem abc_radical_unique (w : rw_marked Q e o f M D P)
    (left : AbcRadical Q e o n r) (right : AbcRadical Q e o m s)
    (nm : SameRow Q n m) : SameRow Q r s := by
  apply cd_antisymm w
  · exact (left.2 s right.1).mpr (fun p hp np cover pn =>
      (right.2 s right.1).mp (cd_self w right.1) p hp np cover (cd_move w pn am_refl nm))
  exact (right.2 r left.1).mpr (fun p hp np cover pm =>
    (left.2 r left.1).mp (cd_self w left.1) p hp np cover (cd_move w pm am_refl (am_rev nm)))

theorem abc_radical_exists (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ r, AbcRadical Q e o n r := by
  obtain ⟨r,h⟩ := abc_indicator_exists w hn nn
  exact ⟨r,abc_indicator_radical w hn h⟩

theorem abc_radical_iff (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    AbcRadical Q e o n r ↔ AbcIndicator Q e o n r := by
  refine ⟨?_,abc_indicator_radical w hn⟩
  intro rad
  obtain ⟨s,hs⟩ := abc_indicator_exists w hn nn
  have sr := abc_radical_unique w (abc_indicator_radical w hn hs) rad am_refl
  exact ⟨rad.1,fun ro => hs.2.1 (am_trans sr ro),fun p hp =>
    ⟨fun pn => tally_move w ((hs.2.2 p hp).1 pn) sr am_refl,
      fun no => tally_move w ((hs.2.2 p hp).2 no) sr am_refl⟩⟩

#print axioms AbcRadical
#print axioms AbcIndicator
#print axioms abc_prime_equal
#print axioms abc_indicator_exists
#print axioms abc_indicator_radical
#print axioms abc_radical_unique
#print axioms abc_radical_exists
#print axioms abc_radical_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
