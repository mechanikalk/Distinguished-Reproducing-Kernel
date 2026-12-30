import BVuNegative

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

/-- Late intervals on the square-root scale, for every fixed factor. -/
def BVuRuns (Q : X → X → Prop) (e o : X) (H : X → X → Prop) : Prop :=
    ∀ m C c, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o C → ¬ SameRow Q C o →
      rc_count Q e o c → ∃ n r l, rc_count Q e o n ∧ Smaller Q e o c n ∧
        BWnRoot Q e o n r ∧ am_mul Q e o C r l ∧ ∀ j t x y z, rc_count Q e o j →
          Within Q e o j l → IntrinsicSum Q n j t → BOTotal Q e o H t x →
          am_mul Q e o m x y → am_mul Q e o t t z → Box Q e o y z

/-- The cutoff and its sign precede the choice of any presentation
    of the stopped weights. -/
def BVuExcess (Q : X → X → Prop) (e o i r : X) (H : X → X → Prop) : Prop :=
    ∃ n v, rc_count Q e o n ∧ Smaller Q e o r n ∧ BOTotal Q e o H n v ∧
      Smaller Q e o v o ∧ ∀ W, BInStack Q e o (BAOnes Q e) i W →
        ∃ x y, BOTotal Q e o (BSzKeep Q e o W W) n x ∧
          BOTotal Q e o (BSzRest Q e o W H) n y ∧ Smaller Q e o o x ∧ IntrinsicSum Q x y v

/-- Only the single test at k is required. A further full pass still
    falls in the triangle exactly when the combined depth is below k. -/
theorem bvu_growth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BInStack Q e o (BUCoeff Q e o A B h) i G)
    (pow : rpow_at Q e o q i r) (walk : BORepeat Q e o G j H)
    (ij : IntrinsicSum Q i j l) (fade : BOFades Q e o (BUCoeff Q e o A B h) k) :
    (Within Q e o l k → BVuRuns Q e o H) ∧
    (Smaller Q e o l k → BVuExcess Q e o i r H) := by
  have src := (bu_reading w hA hB mask).1
  have data := (bin_layer w src path).2
  have out := (bo_layer w data walk).2
  constructor
  · intro lk
    obtain ⟨back,flat⟩ := bvu_layers w hA hB mask nh path walk ij lk fade
    obtain ⟨small,recur⟩ := bvu_read w back
    exact bwn_runs w out flat small recur
  rintro ⟨d,hd,nd,ld⟩
  obtain ⟨a,ha,ad⟩ := (rc_cases hd).resolve_left nd
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,jb⟩ := plus j e
  obtain ⟨c,lc⟩ := plus l e
  have ic := az_rotate w ij jb lc
  have ck : Within Q e o c k := ⟨a,ha,defect_assoc w lc (an_swap w ad) ld⟩
  have step := bvu_layers w hA hB mask nh path (bo_more walk jb) ic ck fade
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w prime pow q).1 am_refl)
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have first := (bin_threshold w two prime src unit path pow).1
  exact bvu_excess w out hr nr (bvu_first w hr nr first walk) (bvu_read w step.1).2 two prime pow

#print axioms BVuRuns
#print axioms BVuExcess
#print axioms bvu_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
