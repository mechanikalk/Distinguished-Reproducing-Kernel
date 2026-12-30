import AbcDirectUnion
import AbcDirectReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r H T U : X}

/-- Test a positive prime power using the original endpoints. The
    predecessor of p tests the next power of p, while a prime degree
    through H missing the gap must give agreement modulo p. -/
def AbcDirectProbe (Q : X → X → Prop) (e o a b c n H T : X) : Prop :=
  rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
    ∀ p j A B l C G, CountPrime Q e o p → (¬ SameRow Q j o) →
      rpow_at Q e o p j A → am_mul Q e o p A B → rc_count Q e o l → IntrinsicSum Q l e p →
      rpow_at Q e o a l C → rpow_at Q e o c l G →
      (CountDvd Q e o A T ↔ (¬ CountDvd Q e o p n) ∧ CongruentCount Q e o B C G ∧
        ∃ d x z, CountPrime Q e o d ∧ (¬ CountDvd Q e o d b) ∧ Within Q e o d H ∧
          rpow_at Q e o a d x ∧ rpow_at Q e o c d z ∧ CongruentCount Q e o p x z)

/-- The simultaneous multiplier passes the residue tests. Conversely,
    a successful test supplies a degree whose multiplier contains
    the entire prime power, independently of the names of the outputs. -/
theorem abc_direct_probe (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (hH : rc_count Q e o H) :
    ∃ T, AbcDirectProbe Q e o a b c n H T ∧ AbcDirectUnion Q e o a b c H T := by
  obtain ⟨T,union,nT,test⟩ := abc_direct_union w base hH
  refine ⟨T,⟨union.1,nT,?_⟩,union⟩
  intro p j A B l C G hp nj pj pA hl lp al cl
  refine (test p j A hp nj pj).trans ?_
  constructor
  · rintro ⟨d,x,y,z,m,s,q,U,hd,db,dH,data,AU⟩
    have read := (abc_direct_reading w base hd db data).2.2.1
    obtain ⟨miss,xz,CG⟩ := (read.2.2 p j A B l C G hp nj pj pA hl lp al cl).mp AU
    exact ⟨miss,CG,d,x,z,hd,db,dH,data.1.1,data.1.2.1,xz⟩
  rintro ⟨miss,CG,d,x,z,hd,db,dH,ax,cz,xz⟩
  obtain ⟨X',y,Z,m,s,q,U,data⟩ := abc_direct_data w base hd.1 hd.2.1
  have read := (abc_direct_reading w base hd db data).2.2.1
  have xX := residue_of_row w hp.1 hp.2.1 (abc_power_count w base.1 ax)
    (rpow_unique w ax data.1.1)
  have zZ := residue_of_row w hp.1 hp.2.1 (abc_power_count w (abc_positive w base).1 cz)
    (rpow_unique w cz data.1.2.1)
  have XZ := residue_trans w hp.1 (residue_symm xX) (residue_trans w hp.1 xz zZ)
  exact ⟨d,X',y,Z,m,s,q,U,hd,db,dH,data,
    (read.2.2 p j A B l C G hp nj pj pA hl lp al cl).mpr ⟨miss,XZ,CG⟩⟩

/-- Every prime has a predecessor and both power readings exist.
    Thus the two tests agree at all positive prime powers. -/
theorem abc_direct_probe_unique (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (first : AbcDirectProbe Q e o a b c n H T)
    (last : AbcDirectProbe Q e o a b c n H U) : SameRow Q T U := by
  refine abc_fold_power_unique w first.1 first.2.1 last.1 last.2.1 ?_
  intro p j A hp nj pj
  obtain ⟨l,hl,lp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨B,_,pA⟩ := cd_mul w hp.1 (abc_power_count w hp.1 pj)
  obtain ⟨C,_,al,_⟩ := rpow_total w (cd_axis w ha) hl
  obtain ⟨G,_,cl,_⟩ := rpow_total w (cd_axis w hc) hl
  exact (first.2.2 p j A B l C G hp nj pj pA hl lp al cl).trans
    (last.2.2 p j A B l C G hp nj pj pA hl lp al cl).symm

#print axioms AbcDirectProbe
#print axioms abc_direct_probe
#print axioms abc_direct_probe_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
