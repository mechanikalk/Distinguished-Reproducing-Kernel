import BEInvert
import BEColumn
import BEOutside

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

theorem be_one (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) : BEOne Q e o A B := by
  intro b h p g two hh bh hp keep ph j
  have data := bu_data w (bu_law w hA hB hh)
  have out := bu_data w (bu_law w hA hB (count_mul w hp.1 hh ph))
  have odd : ¬ SameRow Q p b := fun pb => keep (cd_move w bh (am_rev pb) am_refl)
  obtain ⟨a,fp⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨box,filter⟩ := be_column w hA hB hh hp keep ph fp
  exact be_fades w data out hp two odd box filter j

/-- Each layer after any finite additional omission still tests
    precisely the original growth assertion. -/
theorem be_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (th : am_mul Q e o t h g)
    (path : BORepeat Q e o (BUCoeff Q e o A B g) j G) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o G := by
  obtain ⟨hh,⟨b,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have data := bu_data w (bu_law w hA hB (count_mul w ht hh th))
  have same : BOAgree Q e o (BUCoeff Q e o A B g) (BUCoeff Q e o A B g) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  exact (be_finite w hA hB (be_one w hA hB) two hh bh ht nt th j).trans
    (bo_replace w data data same path am_refl)

/-- At every retained prime after the extra omissions, the original
    column and the divisor passes still use the same projective count. -/
theorem be_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hg : rc_count Q e o g)
    (path : BORepeat Q e o (BUCoeff Q e o A B g) j G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p g)
    (grid : BUCount Q e o A B p N) (ep : IntrinsicSum Q e p T)
    (tj : IntrinsicSum Q T j S) (got : G p v) : IntrinsicSum Q N v S := by
  obtain ⟨_,_,hy,single⟩ := bu_count w hA hB hp
  have hN := count_move w hy (single p N am_refl grid)
  obtain ⟨u,old,Nu⟩ := bu_prime w hp hN grid keep ep
  exact az_rotate w Nu (bo_prime w (bu_data w (bu_law w hA hB hg))
    (bu_start am_refl am_refl) path hp old got) tj

#print axioms be_one
#print axioms be_omit
#print axioms be_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
