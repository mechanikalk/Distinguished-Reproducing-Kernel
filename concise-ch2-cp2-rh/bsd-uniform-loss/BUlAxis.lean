import BUlBand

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- On either axis the same prime square gives a negative entry
    throughout the prescribed range, with no size hypothesis. -/
theorem bul_axis (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (axis : SameRow Q A o ∨ SameRow Q B o)
    (two : IntrinsicSum Q e e r) (hJ : rc_count Q e o J) (rJ : Within Q e o r J)
    {U' : X → Prop} (good : BVOutside Q e o U')
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p d, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
      U' p ∧ am_mul Q e o p p d ∧ BUlBand Q e o A B h J d ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i J →
        ∃ y, G d y ∧ Smaller Q e o y o := by
  obtain ⟨p,hp,pt,ph,_,hit,band⟩ := bpy_select w hA hB mask nh axis two hJ rJ good ht nt
  obtain ⟨d,_,_,_,_,_,pp,_,_,_,_,_,_,_,flips,_⟩ := band
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  have src := (bu_reading w hA hB mask).1
  have all : ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i J →
      ∃ y, G d y ∧ Smaller Q e o y o := by
    intro i G path ij
    obtain ⟨y,dy⟩ := (bo_layer w src path).2.1 d hd nd
    have unit := bk_unit w (bu_start am_refl am_refl) path
    rcases (flips i G path ij).1 e d e y (count_one w) (am_one_live w)
      (am_one_right w (cd_axis w hd)) unit dy with ⟨u,hu,eu,_,_⟩|⟨u,hu,yu,_,z,hz,ez⟩
    · exact (am_one_live w (ro_proper w (roc_nonnegative w (count_one w))
        (roc_nonnegative w hu) eu).1).elim
    have nu : ¬ SameRow Q u o := fun uo => am_one_live w
      (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w hz)
        ((ag_rows w am_refl am_refl uo).mp ez)).1
    exact ⟨y,dy,u,hu,nu,yu⟩
  obtain ⟨G,path⟩ := bo_supply (F := BUCoeff Q e o A B h) hJ
  obtain ⟨y,dy,neg⟩ := all J G path (bo_inside w)
  exact ⟨p,d,hp,pt,ph,hit,pp,bul_band w hA hB mask nh path hd nd dy neg,all⟩

#print axioms bul_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
