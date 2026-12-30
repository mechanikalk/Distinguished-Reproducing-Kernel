import BMdFamily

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

/-- An actual first scan beyond each requested lower endpoint. -/
def BMdPeaks (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (k : X) : Prop :=
  ∀ b, rc_count Q e o b → ∃ n u v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
    Within Q e o b n ∧ BOScan Q e o (BSmSize Q e o G) o n u ∧
    am_mul Q e o k u v ∧ Within Q e o n v

theorem bmd_peaks (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (scale : BMagCover Q e o s (BSmSize Q e o G))
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qs : am_mul Q e o q s g) (qg : am_mul Q e o q g k) :
    BMdPeaks Q e o G k ∧ ¬ BSzFlat Q e o (BSmSize Q e o G) ∧
      ¬ BOThin Q e o (BSmSize Q e o G) := by
  have hp := rc_succ (count_one w) two
  have hq := count_mul w hp hp four
  have hk := count_mul w hq (count_mul w hq hs qs) qg
  have src := bmag_size_data w data
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o G i a → rc_count Q e o a := fun _ _ _ _ hit => hit.1
  have large : ¬ BSzFlat Q e o (BSmSize Q e o G) := by
    intro flat
    obtain ⟨_,hb,late⟩ := flat k hk
    exact bmag_obstruction w src pos hs ns scale two four qs qg hb late
  exact ⟨fun _ hb => bcl_witness w src pos hs ns scale two four qs qg hb,
    large,fun thin => large (bmag_flat w src pos thin)⟩

#print axioms BMdPeaks
#print axioms bmd_peaks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
