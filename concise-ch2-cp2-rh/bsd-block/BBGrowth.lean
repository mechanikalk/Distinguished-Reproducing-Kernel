import BBMarks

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

/-- A common finite exception works at every supported index and all exponents.
    The sum of the double total and its middle scan falls short by at least r. -/
def BBGrowth (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ r, rc_count Q e o r → ¬ SameRow Q r o →
    ∃ g, rc_count Q e o g ∧ ¬ SameRow Q g o ∧
      ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
        (∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p g) →
        BLWeight Q e o G n x →
        (∀ p b y t, CountPrime Q e o p → ¬ CountDvd Q e o p g → am_mul Q e o p n b →
          BLWeight Q e o G b y → am_mul Q e o r x t → Within Q e o t y) ∧
        (¬ SameRow Q n e → rc_count Q e o x ∧ Within Q e o r x ∧
          ∀ a u s z v t, rc_count Q e o a → IntrinsicSum Q a e n →
            BOTotal Q e o G n u →
            BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s →
            BOTotal Q e o (BLIndex Q) n z →
            IntrinsicSum Q u s v → IntrinsicSum Q v r t → Within Q e o t z)

theorem bb_growth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (free : BUIndependent Q e o A B l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) : BBGrowth Q e o G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have unit := path (fun _ H => H e e) (fun _ _ => bu_start am_refl am_refl)
    (fun _ _ _ old _ => bo_initial w (cd_self w (count_one w)) old)
  have fac := bb_factor w hA hB hh path
  intro r hr nr
  obtain ⟨g,hg,ng,good⟩ := bb_marks w hA hB mask nh hl nl free path hr
  refine ⟨g,hg,ng,?_⟩
  intro n x hn nn avoid nx
  refine ⟨fun _ _ _ _ hp pg pn by' rx => bb_lower_step w data fac hr good hp pg hn nn avoid pn nx by' rx,?_⟩
  intro ne
  obtain ⟨hx,rx⟩ := bb_lower w data unit fac hr nr good hn nn ne avoid nx
  refine ⟨hx,rx,?_⟩
  intro a u s z v t ha an' total scan index us vr
  obtain ⟨b,sx⟩ := (an_group w).reversible.toProbeSum.total s x
  have cut := bl_cut w data unit (bl_data w data) (bl_reproduce w data unit)
    hn nn ne ha an' nx total scan index sx
  obtain ⟨d,hd,rd⟩ := rx
  exact ⟨d,hd,defect_assoc w vr rd (defect_assoc w us sx cut)⟩

#print axioms BBGrowth
#print axioms bb_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
