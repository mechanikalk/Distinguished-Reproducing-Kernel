import AbcFoldResidue
import AbcFoldSplit
import AbcFoldFresh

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

variable {H E U : X}

/-- a records the primes of ugv above H, b records the primes of E.
    U is the remaining factor of E after removing b once. -/
def AbcFoldRecord (Q : X → X → Prop) (e o H d x y z m t v a U : X) : Prop :=
  ∃ u g n r s q E b, AbcPoint Q e o u g v n r ∧ AbcPoint Q e o x y z m s ∧
    rpow_at Q e o u d x ∧ rpow_at Q e o v d z ∧
    (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e ∧ CountDvd Q e o i g) ∧
    rc_count Q e o E ∧ (¬ SameRow Q E o) ∧ am_mul Q e o d E q ∧ am_mul Q e o g q y ∧
    (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i d →
      CongruentCount Q e o i E e) ∧ CountCoprime Q e o n E ∧
    AbcFoldRough Q e o H n a ∧ AbcRadical Q e o E b ∧ am_mul Q e o a b t ∧
    rc_count Q e o U ∧ am_mul Q e o b U E

theorem abc_fold_record (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dd : am_mul Q e o d d H)
    (trial : AbcFoldTrial Q e o H d x y z m t) :
    ∃ v a U, AbcFoldRecord Q e o H d x y z m t v a U := by
  obtain ⟨s,out⟩ := abc_fold_trial w trial
  obtain ⟨u,g,v,n,r,q,base,ux,vz,hq,nq,gq,all⟩ := abc_fold_roots w trial nd
  have hH := count_mul w hd hd dd
  have dH := count_square_bound w hd dd
  have read := fun i hi ni low =>
    abc_fold_residue w base out ux vz hd hq gq hi ni (all i hi ni low).1 (all i hi ni low).2.2
  obtain ⟨E,hE,nE,dE,unit⟩ := abc_fold_normal w hd nd dd nq read
  have cop := abc_fold_fresh w base out hd nd ux vz hq hE dE gq unit
  obtain ⟨a,b,ra,rb,ab⟩ := abc_fold_split w hH hd nd dH base out ux vz
    (fun p hp low => (all p hp.1 hp.2.1 low).2.2) hE nE dE gq cop trial.2.2.2.2.2.2.2.2
  obtain ⟨U,hU,bU⟩ := (rb.2 E hE).mpr (fun _ _ _ _ pE => pE)
  exact ⟨v,a,U,u,g,n,r,s,q,E,b,base,out,ux,vz,all,hE,nE,dE,gq,unit,cop,ra,rb,ab,hU,bU⟩

theorem abc_fold_counts (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (data : AbcFoldRecord Q e o H d x y z m t v a U) :
    rc_count Q e o z ∧ (¬ SameRow Q z o) ∧ rc_count Q e o t ∧ (¬ SameRow Q t o) ∧
    rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
    rc_count Q e o U ∧ (¬ SameRow Q U o) := by
  obtain ⟨_,_,_,_,_,_,_,_,base,out,_,_,_,hE,nE,_,_,_,_,ra,rb,ab,hU,bU⟩ := data
  obtain ⟨hv,nv,hn,nn,_⟩ := abc_positive w base
  obtain ⟨hz,nz,_⟩ := abc_positive w out
  obtain ⟨_,cut⟩ := abc_fold_prefix w hH
  obtain ⟨_,_,nA,_,uniq,_⟩ := abc_fold_rough w hH cut hn nn base.2.2.2.2.2.2.2
  have na : ¬ SameRow Q a o := fun ao => nA (am_trans (uniq a ra) ao)
  have nb := ((abc_radical_iff w hE nE).mp rb).2.1
  exact ⟨hz,nz,count_mul w ra.1 rb.1 ab,aq_live w ab na nb,hv,nv,ra.1,na,hU,
    fun Uo => nE ((am_zero w bU).mpr (.inr Uo))⟩

#print axioms AbcFoldRecord
#print axioms abc_fold_record
#print axioms abc_fold_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
