import ReturnPositiveLabInverse
import ReturnReadingCriterion

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Keep only positive transport in the radial trial. -/
def pmv_keep (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ co_overlap Q D H ∧
    ∀ z, (∀ t w, Q e t → Chain J J t w → Q z w) → z=a

theorem pmv_axis (r : pmv_keep Q e o D) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,_,keep⟩
  · exact .inl eq
  have twice := pmv_join p p
  obtain ⟨z,ez⟩ := twice.1.1 e
  have za := keep z (fun _ _ et tw => twice.2.2 ez tw et)
  subst z
  exact .inr ⟨_,_,twice,ez⟩

theorem pmv_keep_of (r : rg_keep Q e o D) : pmv_keep Q e o D := by
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,k⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_of p,k⟩

def pmv_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
    (∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) ∧ pmv_keep Q e o D

theorem pmv_all (h : pmv_base Q e o M) (p : pmv_pair Q H J) : sc_pair Q H J := by
  obtain ⟨sym,step,_,f,_,q,d,fe,_,r⟩ := h
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  exact pmv_reflect sym (pmv_axis r) (ge_off sym nf q) p

theorem pmv_base_exact : pmv_base Q e o M ↔ rdr_base Q e o M := by
  constructor
  · intro h
    have all : ∀ H J, pmv_pair Q H J → sc_pair Q H J := fun _ _ => pmv_all h
    obtain ⟨sym,step,loc,f,D,q,d,fe,seen,r⟩ := h
    refine ⟨sym,step,loc,f,D,q,d,fe,seen,?_⟩
    intro a ra
    rcases r _ ra with eq|⟨H,J,p,k⟩
    · exact .inl eq
    exact .inr ⟨H,J,all _ _ p,k⟩
  rintro ⟨sym,step,loc,f,D,q,d,fe,seen,r⟩
  exact ⟨sym,step,loc,f,D,q,d,fe,seen,pmv_keep_of r⟩

/-- The product test ranges over motions preserving positive
comparisons. Reflection in its quantifiers is redundant as well. -/
def pmv_datum (Q : X → X → Prop) :=
  (∀ D H, pmv_pair Q D D → pmv_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
  ∃ e o M, pmv_base Q e o M ∧ rg_recur Q M

theorem pmv_exact : pmv_datum Q ↔ rdr_datum Q := by
  constructor
  · rintro ⟨test,e,o,M,h,r⟩
    exact ⟨fun D H p q => test D H (pmv_of p) (pmv_of q),e,o,M,pmv_base_exact.mp h,r⟩
  rintro ⟨test,e,o,M,h,r⟩
  have base := pmv_base_exact.mpr h
  exact ⟨fun D H p q => test D H (pmv_all base p) (pmv_all base q),e,o,M,base,r⟩

theorem pmv_solution : pmv_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  pmv_exact.trans rdr_solution

theorem pmv_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      ((∀ D H, pmv_pair Q D D → pmv_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧ ∃ o M, pmv_base Q e o M ∧ rg_recur Q M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply rdr_equation.trans
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨test,o,M,h,r⟩
    have base := pmv_base_exact.mpr h
    exact ⟨fun D H p q => test D H (pmv_all base p) (pmv_all base q),o,M,base,r⟩
  rintro ⟨test,o,M,h,r⟩
  exact ⟨fun D H p q => test D H (pmv_of p) (pmv_of q),o,M,pmv_base_exact.mp h,r⟩


#print axioms pmv_keep
#print axioms pmv_axis
#print axioms pmv_keep_of
#print axioms pmv_base
#print axioms pmv_all
#print axioms pmv_base_exact
#print axioms pmv_datum
#print axioms pmv_exact
#print axioms pmv_solution
#print axioms pmv_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
