import BBMiddle
import BBGlobal
import BBGrowth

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

theorem bb_negligible (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k)
    (bound : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BLWeight Q e o G n x → BBCube Q e o k n x) : BBNegligible Q e o G := by
  intro t ht
  obtain ⟨u,hu,tt⟩ := cd_mul w ht ht
  obtain ⟨v,hv,uk⟩ := cd_mul w hu hk
  refine ⟨v,hv,?_⟩
  intro n x r s hn nz vn nx tx nn
  exact bb_small w hk ht tt uk hn nz vn ((bl_data w data).2.1 n x hn nz nx)
    (bound n x hn nz nx) tx nn

/-- All conclusions concern the original divisor path, at every index. -/
def BBLayer (Q : X → X → Prop) (e o A B h j : X) (G : X → X → Prop) : Prop :=
  BBFactors Q e o (BLWeight Q e o G) ∧
  (∃ k, rc_count Q e o k ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
    BLWeight Q e o G n x → BBCube Q e o k n x) ∧
  BBNegligible Q e o G ∧
  (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BBMiddle Q e o G) ∧
  (∀ l, rc_count Q e o l → ¬ SameRow Q l o → BUIndependent Q e o A B l → BBGrowth Q e o G)

theorem bb_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) : BBLayer Q e o A B h j G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have data := (bo_layer w src path).2
  have unit := path (fun _ H => H e e) (fun _ _ => one)
    (fun _ _ _ old _ => bo_initial w (cd_self w (count_one w)) old)
  have fac := bb_factor w hA hB hh path
  obtain ⟨c,hc,nc,first⟩ := bb_initial w hA hB hh
  obtain ⟨b,hb,nb,each⟩ := bb_bound w src one hc nc first path
  obtain ⟨k,hk,bound⟩ := bb_global w data fac hb nb each
  have small := bb_negligible w data hk bound
  have fade := bo_replace w src src (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) path am_refl
  exact ⟨fac,⟨k,hk,bound⟩,small,fade.trans (bb_middle w data unit small),
    fun _ hl nl free => bb_growth w hA hB mask nh hl nl free path⟩

#print axioms bb_negligible
#print axioms BBLayer
#print axioms bb_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
