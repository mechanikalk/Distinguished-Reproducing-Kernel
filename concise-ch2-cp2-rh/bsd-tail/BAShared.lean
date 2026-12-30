import BAIdentify
import BAAlternative
import BATail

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Both lists fit the same divisor reading at every retained prime.
    Their affine counts agree there and their index sums differ. -/
def BAShared (Q : X → X → Prop) (e o A B h k : X) (F G : X → X → Prop) : Prop :=
  ∃ t g H, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ am_mul Q e o t h g ∧
    BORepeat Q e o (BUCoeff Q e o A B g) k H ∧
    (BOFades Q e o (BUCoeff Q e o A B h) k ↔ BOThin Q e o H) ∧
    (BOThin Q e o H → BATail Q e o (BUCoeff Q e o A B g)) ∧
    BEFit Q e o A B g F H ∧ BEFit Q e o A B g G H ∧
    ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
      ∃ a b u r, BARead Q e o A B p F a u ∧ BARead Q e o A B p G b r ∧
        SameRow Q a b ∧ ¬ SameRow Q u r

theorem ba_shared (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (list : BVList Q e o A B k F)
    (both : BVOutside Q e o (fun p => ∃ a b u r,
      BARead Q e o A B p F a u ∧ BARead Q e o A B p G b r ∧
      SameRow Q a b ∧ ¬ SameRow Q u r)) :
    BAShared Q e o A B h k F G := by
  obtain ⟨t,ht,nt,all⟩ := bv_join w both (bv_loss w hA hB list)
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨g,hg,th⟩ := cd_mul w ht hh
  obtain ⟨H,path⟩ := bo_supply (F:=BUCoeff Q e o A B g) hk
  have test := be_omit w hA hB mask ht nt th path
  have together := fun p hp (no : ¬ CountDvd Q e o p g) =>
    all p hp (fun hit => no (cd_trans w hit ⟨h,hh,th⟩))
  have left : BEFit Q e o A B g F H := by
    intro p hp no
    obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
    obtain ⟨R,read,rk⟩ := (together p hp no).2 N grid
    refine ⟨R,read,?_⟩
    intro v T got ep
    obtain ⟨S,tk⟩ := (an_group w).reversible.toProbeSum.total T k
    exact (bv_balance w rk (be_prime w hA hB hg path hp no grid ep tk got) tk).mpr am_refl
  refine ⟨t,g,H,ht,nt,th,path,test,fun thin => ba_tail w hA hB mask nk (test.mpr thin) ht nt th,
    left,?_,fun p hp no => (together p hp no).1⟩
  intro p hp no
  obtain ⟨R,read,fit⟩ := left p hp no
  obtain ⟨a,b,_,_,⟨m,pp,fst⟩,⟨n,qq,snd⟩,ab,_⟩ := (together p hp no).1
  obtain ⟨c,ac⟩ := (an_group w).reversible.toProbeSum.total a e
  have tally : BVTally Q e o A B p F c := ⟨m,a,_,pp,fst,ac⟩
  have ae := (ag_rows w am_refl am_refl (bv_single w tally read)).mp ac
  exact ⟨R,⟨n,b,_,qq,snd,(ag_rows w ab am_refl am_refl).mp ae⟩,fit⟩

#print axioms BAShared
#print axioms ba_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
