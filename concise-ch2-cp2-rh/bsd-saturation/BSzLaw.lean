import BSzGrid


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

/-- The count removed from each signed difference, with the two
    independent growth tests on the proper and the full scans. -/
def BSzLaw (Q : X → X → Prop) (e o s : X) (F G W : X → X → Prop) : Prop :=
  BInStack Q e o (BAOnes Q e) s W ∧
  (∀ n y, rc_count Q e o n → ¬ SameRow Q n o → BSzStop Q e o W n →
    W n y → BInLast Q e o G n y) ∧
  (∀ n v, rc_count Q e o n → ¬ SameRow Q n o → BSzRest Q e o W G n v →
    (BSzStop Q e o W n → SameRow Q v o) ∧
    (¬ BSzStop Q e o W n → ∀ x, G n x → SameRow Q v x)) ∧
  BSzFlat Q e o (BSzKeep Q e o W W) ∧ BOThin Q e o (BSzKeep Q e o W W) ∧
  (∀ n x v y, BOTotal Q e o (BSzKeep Q e o W W) n x →
    BOTotal Q e o (BSzRest Q e o W G) n v → BOTotal Q e o G n y → IntrinsicSum Q x v y) ∧
  (BOThin Q e o (BSzRest Q e o W G) ↔ BOThin Q e o G) ∧
  ((∀ i, rc_count Q e o i → Smaller Q e o i s → BOFades Q e o F i) →
    (BOThin Q e o (BSzRest Q e o W G) ↔ BOFades Q e o F s)) ∧
  ∀ H, BORepeat Q e o F s H →
    (∀ n x v y, BOTotal Q e o (BSzKeep Q e o W W) n x →
      BOTotal Q e o (BSzRest Q e o W H) n v → BOTotal Q e o H n y → IntrinsicSum Q x v y) ∧
    (BOThin Q e o (BSzRest Q e o W H) ↔ BOFades Q e o F s)

theorem bsz_law (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (one : F e e) (path : BInStack Q e o F s G) : ∃ W, BSzLaw Q e o s F G W := by
  obtain ⟨W,stack,last⟩ := bsz_last w src one path
  have data := (bin_layer w (ba_ones w) stack).2
  have out := (bin_layer w src path).2
  obtain ⟨flat,small⟩ := bsz_small w stack
  have test := bsz_thin w stack out
  refine ⟨W,stack,last,?_,flat,small,fun _ _ _ _ => bsz_totals w data out,test,
    fun early => test.trans (bin_fade w src path early),
    fun _ full => ⟨fun _ _ _ _ => bsz_totals w data (bo_layer w src full).2,
      bsz_fades w src stack full⟩⟩
  rintro n v hn nn ⟨x,y,keep,ny,xv⟩
  rcases keep with ⟨stop,nx⟩|⟨more,xo⟩
  · have yx := (last n x hn nn stop nx).1 y ny
    exact ⟨fun _ => (an_group w).cancel xv ((rc_add_zero w am_refl).mpr (am_rev yx)) am_refl,
      fun no => (no stop).elim⟩
  exact ⟨fun yes => (more yes).elim,fun _ z nz =>
    am_trans ((rc_add_zero w xo).mp (an_swap w xv)) (out.2.2 n n y z hn nn am_refl ny nz)⟩

/-- Keep the original universal goal on the left. Every full divisor
    layer has the same test after subtracting the universal last weights.
    This proves neither side on its own. -/
theorem bsz_bridge (w : rw_marked Q e o f M D P) :
    BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
      ∀ s W H, BInStack Q e o (BAOnes Q e) s W → BORepeat Q e o (BUCoeff Q e o A B h) s H →
        (BUIndependent Q e o A B s ↔ BOThin Q e o (BSzRest Q e o W H)) := by
  constructor
  · intro goal A B hA hB h mask nh s W H stack full
    have src := (bu_reading w hA hB mask).1
    exact (goal A B hA hB h mask nh s (bo_layer w src full).1).trans
      (bsz_fades w src stack full).symm
  intro test A B hA hB h mask nh s hs
  obtain ⟨W,stack⟩ := bin_supply (F:=BAOnes Q e) hs
  have law := bu_reading w hA hB mask
  obtain ⟨H,full⟩ := law.2.2.1 s hs
  exact (test A B hA hB h mask nh s W H stack full).trans (bsz_fades w law.1 stack full)

#print axioms BSzLaw
#print axioms bsz_law
#print axioms bsz_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
