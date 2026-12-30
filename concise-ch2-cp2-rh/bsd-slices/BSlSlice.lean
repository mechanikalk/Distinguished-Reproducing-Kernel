import BSlProduct
import BSlCopy
import BSlLayer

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

/-- Keep the original value at d*m exactly when m avoids the primes
    dividing t. At all other positive inputs the value is zero. -/
def BSlSlice (Q : X → X → Prop) (e o d t : X) (G : X → X → Prop) : X → X → Prop :=
  BKStride Q e o (BSpRough Q e o t (fun m y => ∃ n, am_mul Q e o d m n ∧ G n y)) d

theorem bsl_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOData Q e o (BSlSlice Q e o d t G) :=
  bk_stride w (bsp_rough_data w (bb_pass_data w data hd nd) ht nt) hd nd

/-- Holding the supported exponents fixed scales the remaining entries
    by the actual coefficient at d. The identity includes zero factors. -/
theorem bsl_value (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t)
    (da : G d a) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (start : BKStride Q e o (BSpRough Q e o t G) d n x)
    (last : BSlSlice Q e o d t G n y) : am_mul Q e o a x y := by
  have ra := am_star_axis w (whole_real w (data.2.1 d a hd nd da))
  refine bsl_column (F:=BSpRough Q e o t G) w
    (bsp_rough_data w (bb_pass_data w data hd nd) ht nt) ra ?_ hd nd hn nn start last
  rintro m u v hm nm (⟨no,uo⟩|⟨yes,mu⟩) (⟨bad,vo⟩|⟨clean,i,dm,iv⟩)
  · exact am_move w (am_zero_right w ra) am_refl (am_rev uo) (am_rev vo)
  · exact (no clean).elim
  · exact (bad yes).elim
  exact bsl_product w data one fac hd nd hm nm
    (fun p hp pm pd => yes p hp pm (cd_trans w pd dt)) dm da mu iv

/-- The endpoint identity on the two actual rows, including the sign. -/
theorem bsl_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t)
    (da : G d a) (hn : rc_count Q e o n)
    (hr : rc_count Q e o r) (re : IntrinsicSum Q r e d)
    (dn : am_mul Q e o d n x) (xr : IntrinsicSum Q x r N)
    (orig : BOTotal Q e o (BSpRough Q e o t G) n u)
    (hit : BOTotal Q e o (BSlSlice Q e o d t G) N v) :
    ∃ z, am_mul Q e o d u z ∧ am_mul Q e o a z v := by
  have rough := bsp_rough_data w data ht nt
  have ra := am_star_axis w (whole_real w (data.2.1 d a hd nd da))
  obtain ⟨z,obs⟩ := (bk_at_data w rough (count_add w (count_mul w hd hn dn) hr xr)).1 d hd nd
  exact ⟨z,bsl_endpoint w rough hd nd hn hr re dn xr orig obs,
    bsl_total (F:=BKStride Q e o (BSpRough Q e o t G) d) w (bsl_data w data hd nd ht nt) ra
      (fun _ _ _ => bsl_value w data one fac hd nd ht nt dt da) obs hit⟩

theorem bsl_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t)
    (da : G d a) (na : ¬ SameRow Q a o) (hj : rc_count Q e o j) :
    BOFades Q e o (BSlSlice Q e o d t G) j ↔ BOFades Q e o G j := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  have copy := bsl_copy w (bsp_rough_data w data ht nt) (bsl_data w data hd nd ht nt)
    hd nd (data.2.1 d a hd nd da) na
    (fun _ _ _ => bsl_value w data one fac hd nd ht nt dt da) hj
  exact copy.trans (bsl_layer w hA hB mask path ht nt)

#print axioms BSlSlice
#print axioms bsl_data
#print axioms bsl_value
#print axioms bsl_read
#print axioms bsl_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
