import BPzReturn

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
variable {G H : X → X → Prop}

/-- Extend one factor by a prime. If the prime already occurs in the
    period, extend the factor that already contains it. The full period
    and this factor then acquire the same multiplier in their scans. -/
theorem bmc_extend (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hb : rc_count Q e o b)
    (ab : am_mul Q e o a b i) (pi' : am_mul Q e o p i n)
    (base : BOScan Q e o (BSpRough Q e o a (BAOnes Q e)) o a x)
    (old : BOScan Q e o (BSpRough Q e o i (BAOnes Q e)) o i r)
    (next : BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n m)
    (xy : am_mul Q e o x y r)
    (live : ∀ q, CountPrime Q e o q → CountDvd Q e o q a → ∀ v, G q v → ¬ SameRow Q v o)
    (pick : ∀ v, G p v → ¬ SameRow Q v o)
    (same : CountDvd Q e o p i → CountDvd Q e o p a) :
    ∃ c z, rc_count Q e o c ∧ ¬ SameRow Q c o ∧ am_mul Q e o c b n ∧
      BOScan Q e o (BSpRough Q e o c (BAOnes Q e)) o c z ∧ am_mul Q e o z y m ∧
      ∀ q, CountPrime Q e o q → CountDvd Q e o q c → ∀ v, G q v → ¬ SameRow Q v o := by
  obtain ⟨c,hc,pa⟩ := cd_mul w hp.1 ha
  have nc := aq_live w pa hp.2.1 na
  obtain ⟨z,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hc nc) (rc_null am_refl) hc
  refine ⟨c,z,hc,nc,am_compose w pa ab pi',scan,?_,?_⟩
  · have small := bop_density w hp ha na pa base scan
    have full := bop_density w hp hi ni pi' old next
    rcases cd_decide w hp.1 hi with hit|miss
    · exact am_compose w (small.1 (same hit)) xy (full.1 hit)
    have avoid : ¬ CountDvd Q e o p a := fun h => miss (cd_trans w h ⟨b,hb,ab⟩)
    obtain ⟨d,_,dp⟩ := (rc_cases hp.1).resolve_left hp.2.1
    exact am_compose w (small.2 avoid d dp) xy (full.2 miss d dp)
  intro q hq qc v qv
  rcases count_euclid w hq hp.1 ha pa qc with qp|qa
  · obtain ⟨u,pu⟩ := data.1 p hp.1 hp.2.1
    have vu := data.2.2 q p v u hq.1 hq.2.1 (bhc_prime w hq hp qp) qv pu
    exact fun vo => pick u pu (am_trans (am_rev vu) vo)
  exact live q hq qa v qv

/-- Assign each prime to a row where it is nonzero. Both the period
    and its number of surviving entries split as exact products. -/
theorem bmc_split (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (pick : ∀ p, CountPrime Q e o p →
      (∀ v, G p v → ¬ SameRow Q v o) ∨ (∀ v, H p v → ¬ SameRow Q v o))
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ m, BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
    ∃ a b x y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      am_mul Q e o a b t ∧ am_mul Q e o x y m ∧
      BOScan Q e o (BSpRough Q e o a (BAOnes Q e)) o a x ∧
      BOScan Q e o (BSpRough Q e o b (BAOnes Q e)) o b y ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p a → ∀ v, G p v → ¬ SameRow Q v o) ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p b → ∀ v, H p v → ¬ SameRow Q v o) := by
  refine count_prime_induction w ht nt (fun i =>
    ∀ m, BOScan Q e o (BSpRough Q e o i (BAOnes Q e)) o i m →
    ∃ a b x y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      am_mul Q e o a b i ∧ am_mul Q e o x y m ∧
      BOScan Q e o (BSpRough Q e o a (BAOnes Q e)) o a x ∧
      BOScan Q e o (BSpRough Q e o b (BAOnes Q e)) o b y ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p a → ∀ v, G p v → ¬ SameRow Q v o) ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p b → ∀ v, H p v → ¬ SameRow Q v o)) ?_ ?_
  · intro i ie m scan
    have he := count_one w
    have ne := am_one_live w
    have me := bge_scan_one w (count_move w he (am_rev ie))
      (fun io => ne (am_trans (am_rev ie) io)) scan ie
    have one := bo_initial w (cd_zero w he am_refl)
      (bsp_rough_one w he ne (show BAOnes Q e e e from am_refl))
    exact ⟨e,e,e,e,he,ne,he,ne,am_move w am_one_left am_refl am_refl (am_rev ie),
      am_move w am_one_left am_refl am_refl (am_rev me),one,one,
      fun p hp pe => (bsp_avoid_unit w e p hp pe pe).elim,
      fun p hp pe => (bsp_avoid_unit w e p hp pe pe).elim⟩
  intro p i n hp hi ni prev pi' m next
  obtain ⟨r,old⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hi ni) (rc_null am_refl) hi
  obtain ⟨a,b,x,y,ha,na,hb,nb,ab,xy,left,right,g,h⟩ := prev r old
  have side : ((∀ v, G p v → ¬ SameRow Q v o) ∧ (CountDvd Q e o p i → CountDvd Q e o p a)) ∨
      ((∀ v, H p v → ¬ SameRow Q v o) ∧ (CountDvd Q e o p i → CountDvd Q e o p b)) := by
    rcases cd_decide w hp.1 hi with hit|miss
    · rcases count_euclid w hp ha hb ab hit with pa|pb
      · exact .inl ⟨g p hp pa,fun _ => pa⟩
      exact .inr ⟨h p hp pb,fun _ => pb⟩
    rcases pick p hp with gp|hpp
    · exact .inl ⟨gp,fun hit => (miss hit).elim⟩
    exact .inr ⟨hpp,fun hit => (miss hit).elim⟩
  rcases side with ⟨gp,pa⟩|⟨hpp,pb⟩
  · obtain ⟨c,z,hc,nc,cb,scan,zy,live⟩ :=
      bmc_extend w data hp hi ni ha na hb ab pi' left old next xy g gp pa
    exact ⟨c,b,z,y,hc,nc,hb,nb,cb,zy,scan,right,live,h⟩
  have ry := cd_axis w (bge_scan w hb nb right).1
  obtain ⟨c,z,hc,nc,ca,scan,zx,live⟩ := bmc_extend w out hp hi ni hb nb ha
    (aq_comm w ab (cd_axis w hb)) pi' right old next (aq_comm w xy ry) h hpp pb
  exact ⟨a,c,x,z,ha,na,hc,nc,aq_comm w ca (cd_axis w ha),
    aq_comm w zx (cd_axis w (bge_scan w ha na left).1),left,scan,g,live⟩

#print axioms bmc_extend
#print axioms bmc_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
