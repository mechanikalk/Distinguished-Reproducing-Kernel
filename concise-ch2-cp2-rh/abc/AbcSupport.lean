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
variable {e o f a b c n p t x : X}

/-- Test the three rows against one image. -/
def AbcAtMostOne (I : X → Prop) (a b c : X) : Prop :=
  (I a → ¬ I b) ∧ (I a → ¬ I c) ∧ (I b → ¬ I c)

/-- Record both what the image meets and which of the three rows
    zero, a and c coincide after taking remainders. -/
def AbcSupportAt (Q : X → X → Prop) (e o p a b c n : X) (I : X → Prop) : Prop :=
  (I n ↔ I a ∨ I b ∨ I c) ∧ AbcAtMostOne I a b c ∧
  (I a ↔ CongruentCount Q e o p a o) ∧
  (I b ↔ CongruentCount Q e o p a c) ∧
  (I c ↔ CongruentCount Q e o p c o) ∧
  (I n ↔ CongruentCount Q e o p a o ∨ CongruentCount Q e o p a c ∨ CongruentCount Q e o p c o)

theorem abc_support_coprime (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (sum : IntrinsicSum Q a b c) (cop : CountCoprime Q e o a b) :
    CountCoprime Q e o a c ∧ CountCoprime Q e o b c :=
  ⟨fun d hd da dc => cop d hd da (cd_diff w hd hb da dc sum),
   fun d hd db dc => cop d hd (cd_diff w hd ha db dc (an_swap w sum)) db⟩

theorem abc_support_disjoint (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (sum : IntrinsicSum Q a b c) (cop : CountCoprime Q e o a b)
    (hp : CountPrime Q e o p) {I : X → Prop} (read : ∀ x, I x ↔ CountDvd Q e o p x) :
    AbcAtMostOne I a b c := by
  obtain ⟨ac,bc⟩ := abc_support_coprime w ha hb sum cop
  exact ⟨fun ia ib => hp.2.2.1 (cop p hp.1 ((read a).mp ia) ((read b).mp ib)),
    fun ia ic => hp.2.2.1 (ac p hp.1 ((read a).mp ia) ((read c).mp ic)),
    fun ib ic => hp.2.2.1 (bc p hp.1 ((read b).mp ib) ((read c).mp ic))⟩

/-- Conversely a shared nonunit divisor would give a single immediate
    image containing both summands. The image test does not mention primes. -/
theorem abc_support_disjoint_iff (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (na : ¬ SameRow Q a o)
    (sum : IntrinsicSum Q a b c) :
    CountCoprime Q e o a b ↔ ∀ A B, pmv_pair Q A B →
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) →
      AbcAtMostOne (RowMoved Q (rc_count Q e o) A) a b c := by
  constructor
  · intro cop A B pair test
    obtain ⟨p,ep⟩ := pair.1.1 e
    have hp : CountPrime Q e o p := (count_prime_motion w).mpr ⟨A,B,pair,ep,test⟩
    exact abc_support_disjoint w ha hb sum cop hp (count_image_action w pair ep)
  intro separate d hd da db
  rcases hs_row_cases w d e with de|ne
  · exact de
  have nd : ¬ SameRow Q d o := by
    obtain ⟨k,_,dk⟩ := da
    exact fun h => na ((am_zero w dk).mpr (.inl h))
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  obtain ⟨A,B,pair,ep,test⟩ := (count_prime_motion w).mp hp
  have read := count_image_action w pair ep
  exact ((separate A B pair test).1 ((read a).mpr (cd_trans w pd da))
    ((read b).mpr (cd_trans w pd db))).elim

theorem abc_support_product (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (ab : am_mul Q e o a b t) (tc : am_mul Q e o t c n) (hp : CountPrime Q e o p) :
    CountDvd Q e o p n ↔ CountDvd Q e o p a ∨ CountDvd Q e o p b ∨ CountDvd Q e o p c := by
  have ht := count_mul w ha hb ab
  constructor
  · intro pn
    rcases count_euclid w hp ht hc tc pn with pt|pc
    · rcases count_euclid w hp ha hb ab pt with pa|pb
      · exact .inl pa
      exact .inr (.inl pb)
    exact .inr (.inr pc)
  rintro (pa|pb|pc)
  · exact cd_trans w (cd_trans w pa ⟨b,hb,ab⟩) ⟨c,hc,tc⟩
  · exact cd_trans w (cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩) ⟨c,hc,tc⟩
  exact cd_trans w pc ⟨t,ht,aq_comm w tc (cd_axis w hc)⟩

theorem abc_support_zero (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    CountDvd Q e o p x ↔ CongruentCount Q e o p x o := by
  refine ⟨?_,residue_zero_dvd w hp.1⟩
  rintro ⟨k,hk,pk⟩
  exact residue_symm (residue_add_multiple w (rc_null am_refl) hp.1 hp.2.1 hk pk
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1)

theorem abc_support_gap (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (sum : IntrinsicSum Q a b c) (hp : CountPrime Q e o p) :
    CountDvd Q e o p b ↔ CongruentCount Q e o p a c := by
  refine ⟨?_,residue_gap_dvd w hp.1 hb sum⟩
  rintro ⟨k,hk,pk⟩
  exact residue_add_multiple w ha hp.1 hp.2.1 hk pk sum

/-- The product and the three residue comparisons detect exactly the
    same immediate images. A hit determines which term contributed it. -/
theorem abc_support_at (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (sum : IntrinsicSum Q a b c) (cop : CountCoprime Q e o a b)
    (ab : am_mul Q e o a b t) (tc : am_mul Q e o t c n)
    (hp : CountPrime Q e o p) {I : X → Prop} (read : ∀ x, I x ↔ CountDvd Q e o p x) :
    AbcSupportAt Q e o p a b c n I := by
  have prod := abc_support_product w ha hb (count_add w ha hb sum) ab tc hp
  have split : I n ↔ I a ∨ I b ∨ I c := by
    constructor
    · intro hit
      rcases prod.mp ((read n).mp hit) with pa|pb|pc
      · exact .inl ((read a).mpr pa)
      · exact .inr (.inl ((read b).mpr pb))
      exact .inr (.inr ((read c).mpr pc))
    rintro (ia|ib|ic)
    · exact (read n).mpr (prod.mpr (.inl ((read a).mp ia)))
    · exact (read n).mpr (prod.mpr (.inr (.inl ((read b).mp ib))))
    exact (read n).mpr (prod.mpr (.inr (.inr ((read c).mp ic))))
  have ra := (read a).trans (abc_support_zero w hp)
  have rb := (read b).trans (abc_support_gap w ha hb sum hp)
  have rc := (read c).trans (abc_support_zero w hp)
  refine ⟨split,abc_support_disjoint w ha hb sum cop hp read,ra,rb,rc,?_⟩
  constructor
  · intro hit
    rcases split.mp hit with ia|ib|ic
    · exact .inl (ra.mp ia)
    · exact .inr (.inl (rb.mp ib))
    exact .inr (.inr (rc.mp ic))
  rintro (ao|ac|co)
  · exact split.mpr (.inl (ra.mpr ao))
  · exact split.mpr (.inr (.inl (rb.mpr ac)))
  exact split.mpr (.inr (.inr (rc.mpr co)))

/-- Each of the three cases occurs on one triple, 2 + 3 = 5.
    Each term belongs to its own prime image. -/
theorem abc_support_example (w : rw_marked Q e o f M D P) :
    ∃ a b c, IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q a b c ∧
      CountPrime Q e o a ∧ CountPrime Q e o b ∧ CountPrime Q e o c ∧ CountCoprime Q e o a b := by
  obtain ⟨a,d,c,two,aa,five,ha,hc,_⟩ := root_examples w
  obtain ⟨b,three⟩ := (an_group w).reversible.toProbeSum.total a e
  have hb := count_prime_three w two three
  have sum := az_rotate w ((ri_double w two).mp aa) three five
  exact ⟨a,b,c,two,three,sum,ha,hb,hc,(count_coprime_bezout w ha.1 hb.1).mpr
    ⟨e,e,a,b,count_one w,count_one w,am_one_right w (cd_axis w ha.1),
      am_one_right w (cd_axis w hb.1),.inl three⟩⟩

def AbcSupportLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∃ a b c, IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q a b c ∧
    CountPrime Q e o a ∧ CountPrime Q e o b ∧ CountPrime Q e o c ∧ CountCoprime Q e o a b) ∧
  ∀ a b c, rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
    IntrinsicSum Q a b c →
    (CountCoprime Q e o a b ↔ ∀ A B, pmv_pair Q A B →
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) →
      AbcAtMostOne (RowMoved Q (rc_count Q e o) A) a b c) ∧
    (CountCoprime Q e o a b →
      Smaller Q e o a c ∧ Smaller Q e o b c ∧ CountCoprime Q e o a c ∧ CountCoprime Q e o b c ∧
      ∀ t n, am_mul Q e o a b t → am_mul Q e o t c n →
        (∀ p, CountPrime Q e o p → AbcSupportAt Q e o p a b c n (CountDvd Q e o p)) ∧
        ∀ A B p, pmv_pair Q A B → A e p →
          ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) →
          AbcSupportAt Q e o p a b c n (RowMoved Q (rc_count Q e o) A))

theorem abc_support_laws (w : rw_marked Q e o f M D P) : AbcSupportLaws Q e o := by
  refine ⟨abc_support_example w,?_⟩
  intro a b c ha hb na nb sum
  refine ⟨abc_support_disjoint_iff w ha hb na sum,?_⟩
  intro cop
  obtain ⟨ac,bc⟩ := abc_support_coprime w ha hb sum cop
  refine ⟨⟨b,hb,nb,sum⟩,⟨a,ha,na,an_swap w sum⟩,ac,bc,?_⟩
  intro t n ab tc
  refine ⟨fun _ hp => abc_support_at w ha hb sum cop ab tc hp (fun _ => Iff.rfl),?_⟩
  intro A B p pair ep test
  have hp : CountPrime Q e o p := (count_prime_motion w).mpr ⟨A,B,pair,ep,test⟩
  exact abc_support_at w ha hb sum cop ab tc hp (count_image_action w pair ep)

#print axioms AbcAtMostOne
#print axioms AbcSupportAt
#print axioms abc_support_coprime
#print axioms abc_support_disjoint
#print axioms abc_support_disjoint_iff
#print axioms abc_support_product
#print axioms abc_support_zero
#print axioms abc_support_gap
#print axioms abc_support_at
#print axioms abc_support_example
#print axioms AbcSupportLaws
#print axioms abc_support_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
