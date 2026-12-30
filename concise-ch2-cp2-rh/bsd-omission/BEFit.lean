import BEPrime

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

/-- The exception count is used in the coefficient construction
    itself. At each retained prime every reading must fit. -/
def BEFit (Q : X → X → Prop) (e o A B g : X) (H G : X → X → Prop) : Prop :=
  ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
    ∃ R, BVTally Q e o A B p H R ∧ ∀ v T, G p v → IntrinsicSum Q e p T →
      IntrinsicSum Q R v T

/-- One choice clears the exceptions for a fixed list at every depth.
    The growth measurement stays unchanged through that very choice. -/
def BEClean (Q : X → X → Prop) (e o A B h s : X) (H : X → X → Prop) : Prop :=
  ∃ t g, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ am_mul Q e o t h g ∧
    ∀ j G, BORepeat Q e o (BUCoeff Q e o A B g) j G →
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o G) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
        ∃ R, BVTally Q e o A B p H R ∧ ∀ v T, G p v → IntrinsicSum Q e p T →
          (IntrinsicSum Q R v T ↔ SameRow Q s j)

theorem be_clean (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (marks : BVList Q e o A B s H) : BEClean Q e o A B h s H := by
  obtain ⟨t,ht,nt,loss⟩ := bv_loss w hA hB marks
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨g,hg,th⟩ := cd_mul w ht hh
  refine ⟨t,g,ht,nt,th,?_⟩
  intro j G path
  refine ⟨be_omit w hA hB mask ht nt th path,?_⟩
  intro p hp keep
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨R,rest,rs⟩ := loss p hp (fun hit => keep (cd_trans w hit ⟨h,hh,th⟩)) N grid
  refine ⟨R,rest,?_⟩
  intro v T got ep
  obtain ⟨S,tj⟩ := (an_group w).reversible.toProbeSum.total T j
  exact bv_balance w rs (be_prime w hA hB hg path hp keep grid ep tj got) tj

/-- An arbitrary successful fit also recovers its depth. The mask can
    be chosen after the list, but its multiplier must be positive. -/
theorem be_length (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (marks : BVList Q e o A B s H) (path : BORepeat Q e o (BUCoeff Q e o A B g) j G)
    (fit : BEFit Q e o A B g H G) : SameRow Q s j := by
  obtain ⟨p,_,hp,_,keep,loss⟩ := bv_witness w (bv_join w (bv_keep hg ng) (bv_loss w hA hB marks))
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨R,rest,rs⟩ := loss N grid
  obtain ⟨U,other,rule⟩ := fit p hp keep
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨T,ep⟩ := plus e p
  obtain ⟨S,tj⟩ := plus T j
  have data := (bo_layer w (bu_data w (bu_law w hA hB hg)) path).2
  obtain ⟨v,got⟩ := data.1 p hp.1 hp.2.1
  exact (bv_balance w rs (be_prime w hA hB hg path hp keep grid ep tj got) tj).mp
    ((ag_rows w (bv_single w other rest) am_refl am_refl).mp (rule v T got ep))

#print axioms BEFit
#print axioms BEClean
#print axioms be_clean
#print axioms be_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
