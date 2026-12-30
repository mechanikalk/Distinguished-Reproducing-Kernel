import AbcFoldRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u g v n r d H a : X}

/-- Starting from the given roots and their common small remainders,
    construct a trial and all quotient readings on that same pair.
    Mutual divisibility restores the supplied rough factor a. -/
theorem abc_fold_attach (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dd : am_mul Q e o d d H)
    (all : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e ∧ CountDvd Q e o i g)
    (ra : AbcFoldRough Q e o H n a) :
    ∃ x y z m t s q E b U, AbcFoldTrial Q e o H d x y z m t ∧ AbcPoint Q e o x y z m s ∧
      rpow_at Q e o u d x ∧ rpow_at Q e o v d z ∧ rc_count Q e o E ∧ (¬ SameRow Q E o) ∧
      am_mul Q e o d E q ∧ am_mul Q e o g q y ∧
      (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i d →
        CongruentCount Q e o i E e) ∧ CountCoprime Q e o n E ∧ AbcRadical Q e o E b ∧
      am_mul Q e o a b t ∧ rc_count Q e o U ∧ am_mul Q e o b U E := by
  obtain ⟨x,y,z,m,s,ux,vz,out,⟨q,hq,gq⟩,_⟩ := abc_fold_power w base hd nd
  have hH := count_mul w hd hd dd
  obtain ⟨_,cut⟩ := abc_fold_prefix w hH
  obtain ⟨_,_,hm,nm,_⟩ := abc_positive w out
  obtain ⟨t,rough,_⟩ := abc_fold_rough w hH cut hm nm out.2.2.2.2.2.2.2
  have pair : AbcFoldPair Q e o H d x z := by
    refine ⟨u,v,base.1,(abc_positive w base).1,ux,vz,?_⟩
    intro i hi ni low
    obtain ⟨ue,ve,_⟩ := all i hi ni low
    exact ⟨ue,ve⟩
  have trial : AbcFoldTrial Q e o H d x y z m t := by
    obtain ⟨hx,hy,nx,ny,cop,xy,prod,_⟩ := out
    exact ⟨hx,hy,nx,ny,cop,xy,prod,pair,rough⟩
  have nq : ¬ SameRow Q q o := fun qo => out.2.2.2.1 ((am_zero w gq).mpr (.inr qo))
  have read := fun i hi ni low =>
    abc_fold_residue w base out ux vz hd hq gq hi ni (all i hi ni low).1 (all i hi ni low).2.2
  obtain ⟨E,hE,nE,dE,unit⟩ := abc_fold_normal w hd nd dd nq read
  have cop := abc_fold_fresh w base out hd nd ux vz hq hE dE gq unit
  obtain ⟨A,b,rA,rb,Ab⟩ := abc_fold_split w hH hd nd (count_square_bound w hd dd) base out ux vz
    (fun p hp low => (all p hp.1 hp.2.1 low).2.2) hE nE dE gq cop rough
  have Aa := cd_antisymm w
    ((rA.2 a ra.1).mpr ((ra.2 a ra.1).mp (cd_self w ra.1)))
    ((ra.2 A rA.1).mpr ((rA.2 A rA.1).mp (cd_self w rA.1)))
  obtain ⟨U,hU,bU⟩ := (rb.2 E hE).mpr (fun _ _ _ _ pE => pE)
  exact ⟨x,y,z,m,t,s,q,E,b,U,trial,out,ux,vz,hE,nE,dE,gq,unit,cop,rb,
    am_move w Ab Aa am_refl am_refl,hU,bU⟩

#print axioms abc_fold_attach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
