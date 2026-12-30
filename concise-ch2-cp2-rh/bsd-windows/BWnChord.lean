import BWnShiftBase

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

/-- All partial double totals in a long interval are controlled by the
    first sum at its left endpoint. -/
def BWnChord (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ c, rc_count Q e o c ∧ ∀ z l n j t a b d h u v x y r, rc_count Q e o z →
      rc_count Q e o l → Within Q e o c l → IntrinsicSum Q z l n →
      rc_count Q e o j → Within Q e o j l → IntrinsicSum Q z j t →
      BOScan Q e o G o z a → BOTotal Q e o G z b → BOTotal Q e o G t d →
      am_mul Q e o j a h → IntrinsicSum Q b h u → IntrinsicSum Q u v d →
      am_mul Q e o m v x → am_mul Q e o l n y → am_mul Q e o y j r → Box Q e o x r

theorem bwn_chord (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (shift : BWnShift Q e o G) : BWnChord Q e o G := by
  intro m hm nm
  obtain ⟨c,hc,late⟩ := shift m hm nm
  refine ⟨c,hc,?_⟩
  intro z l n j t a b d h u v x y r hz hl cl zn hj jl zt slope left right ja bh uv mv ly yj
  exact bop_window w (bo_sum_data w data) hz (count_mul w hl (count_add w hz hl zn) ly)
    (cd_axis w hm) (fun i k s v x hi il zk step av mx =>
      late z l n i k a s v x y hz hl cl zn hi il zk slope step av mx ly)
    hj jl zt left right ja bh uv mv yj

#print axioms BWnChord
#print axioms bwn_chord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
