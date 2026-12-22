import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d m n p q r s x y z : X}

/-- A prime shared by the original product and q must divide the gap b.
    The quotient comparison then forces it to divide d as well.
    Since d is prime, this would force d to divide b. -/
theorem abc_direct_fresh (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o x y z m s)
    (hd : CountPrime Q e o d) (db : ¬ CountDvd Q e o d b)
    (ax : rpow_at Q e o a d x) (cz : rpow_at Q e o c d z)
    (hq : rc_count Q e o q) (bq : am_mul Q e o b q y) :
    CountCoprime Q e o n q := by
  obtain ⟨hc,_,_,nn,_⟩ := abc_positive w base
  obtain ⟨ha,hb,_,nb,_,ab,⟨_,prod,last⟩,_⟩ := base
  obtain ⟨hx,hy,_,_,cop,xy,_⟩ := out
  intro g hg gn gq
  refine (hs_row_cases w g e).resolve_right ?_
  intro ne
  have ng : ¬ SameRow Q g o := by
    obtain ⟨_,_,gt⟩ := gn
    exact fun go => nn ((am_zero w gt).mpr (.inl go))
  obtain ⟨p,hp,pg⟩ := count_prime_factor w hg ng ne
  have pq := cd_trans w pg gq
  have py : CountDvd Q e o p y := cd_trans w pq ⟨b,hb,aq_comm w bq (cd_axis w hq)⟩
  have missX : ¬ CountDvd Q e o p x := fun px => hp.2.2.1 (cop p hp.1 px py)
  have missZ : ¬ CountDvd Q e o p z := fun pz =>
    hp.2.2.1 ((abc_support_coprime w hx hy xy cop).2 p hp.1 py pz)
  have hit := (abc_support_product w ha hb hc prod last hp).mp (cd_trans w pg gn)
  have pb := (hit.resolve_left fun pa => missX (cd_trans w pa (abc_fold_divides w ha hd.2.1 ax))).resolve_right
    fun pc => missZ (cd_trans w pc (abc_fold_divides w hc hd.2.1 cz))
  obtain ⟨A,_,aq⟩ := cd_mul w ha hq
  obtain ⟨B,_,dx⟩ := cd_mul w hd.1 hx
  have AB := abc_fold_quotient w ha hb nb ab ax cz xy hq bq aq dx hp.1 hp.2.1 pb
  have pB := residue_dvd_transport w hp.1 AB (cd_trans w pq ⟨a,ha,aq_comm w aq (cd_axis w hq)⟩)
  have pd := (count_euclid w hp hd.1 hx dx pB).resolve_right missX
  exact db (cd_move w pb (am_rev (abc_prime_equal w hd hp pd)) am_refl)

/-- Each prime of q separates the original endpoints but identifies
    the new ones. Every power of that prime divides q exactly when
    it divides the new gap y, since the original gap contributes none. -/
theorem abc_direct_witness (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o x y z m s)
    (hq : rc_count Q e o q) (bq : am_mul Q e o b q y)
    (cop : CountCoprime Q e o n q) (hp : CountPrime Q e o p) (pq : CountDvd Q e o p q) :
    (¬ CountDvd Q e o p a) ∧ (¬ CountDvd Q e o p c) ∧ CongruentCount Q e o p x z ∧
      (¬ CongruentCount Q e o p a c) ∧
      ∀ j P', rpow_at Q e o p j P' → (CountDvd Q e o P' q ↔ CountDvd Q e o P' y) := by
  obtain ⟨ha,hb,_,nb,_,ab,⟨_,prod,last⟩,_⟩ := base
  obtain ⟨hx,hy,_,ny,_,xy,_⟩ := out
  have old := abc_support_product w ha hb (count_add w ha hb ab) prod last hp
  have pn : ¬ CountDvd Q e o p n := fun hit => hp.2.2.1 (cop p hp.1 hit pq)
  have pb : ¬ CountDvd Q e o p b := fun hit => pn (old.mpr (.inr (.inl hit)))
  have py : CountDvd Q e o p y := cd_trans w pq ⟨b,hb,aq_comm w bq (cd_axis w hq)⟩
  have nq := fun qo => ny ((am_zero w bq).mpr (.inr qo))
  exact ⟨fun pa => pn (old.mpr (.inl pa)),fun pc => pn (old.mpr (.inr (.inr pc))),
    (abc_support_gap w hx hy xy hp).mp py,fun ac => pb ((abc_support_gap w ha hb ab hp).mpr ac),
    fun _ _ pj => abc_fold_witness_strip w hp hb nb pb hq nq bq pj⟩

#print axioms abc_direct_fresh
#print axioms abc_direct_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
