import AbcFinite
import AbcPattern
import AbcDigitLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- One pattern can have many choices of base, terms and digits. -/
def AbcPatternHeight (Q : X → X → Prop) (e o k l A C E c : X) : Prop :=
  ∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧ (¬ SameRow Q a o) ∧
    (¬ SameRow Q b o) ∧ CountCoprime Q e o a b ∧ IntrinsicSum Q a b c ∧
    AbcPattern Q e o k l A C E a b c

/-- A height bound for one fixed tuple of row codes at a time.
    No relation between bounds at different tuples is required. -/
def AbcPatternBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∀ l A C E, rc_count Q e o l → rc_count Q e o A → rc_count Q e o C → rc_count Q e o E →
      ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
        ∀ i x y z c, SameRow Q i l → SameRow Q x A → SameRow Q y C → SameRow Q z E →
          AbcPatternHeight Q e o k i x y z c → Within Q e o c h

theorem abc_digits_patterns (w : rw_marked Q e o f M D P) (bound : AbcDigitBound Q e o) :
    AbcPatternBound Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,check⟩ := bound k hk nk
  intro _ _ _ _ _ _ _ _
  refine ⟨h,hh,nh,?_⟩
  rintro _ _ _ _ c _ _ _ _ ⟨a,b,ha,hb,na,nb,cop,sum,pat⟩
  exact check a b c ha hb na nb cop sum (abc_pattern_short w pat)

theorem abc_patterns_digits (w : rw_marked Q e o f M D P) (bound : AbcPatternBound Q e o) :
    AbcDigitBound Q e o := by
  intro k hk nk
  obtain ⟨N,kN,hN,_⟩ := abc_power w hk nk hk
  obtain ⟨h,hh,nh,check⟩ := abc_finite_four w hk hN (AbcPatternHeight Q e o k) (bound k hk nk)
  refine ⟨h,hh,nh,?_⟩
  intro a b c ha hb na nb cop sum short
  obtain ⟨l,A,C,E,hl,hA,hC,hE,lk,aN,cN,eN,pat⟩ := abc_short_pattern w hk nk kN short
  exact check _ _ _ _ _ hl hA hC hE lk aN cN eN ⟨a,b,ha,hb,na,nb,cop,sum,pat⟩

theorem abc_pattern_iff (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcPatternBound Q e o :=
  (abc_digits_iff_uniform w).trans ⟨abc_digits_patterns w,abc_patterns_digits w⟩

#print axioms AbcPatternHeight
#print axioms AbcPatternBound
#print axioms abc_digits_patterns
#print axioms abc_patterns_digits
#print axioms abc_pattern_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
