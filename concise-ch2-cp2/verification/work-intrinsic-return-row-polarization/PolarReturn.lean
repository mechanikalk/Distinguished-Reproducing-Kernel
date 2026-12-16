import PolarTotals
import PolarPhase
import PolarPairs

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- Even pointwise availability of cube roots would not permit
    a multiplicative inverse of cubing on all scalar rows. -/
theorem pz_section (w : rw_marked Q e o f M D P) :
    ¬ ∃ H : X → X → Prop,
      (∀ r, H e r → SameRow Q r e) ∧
      (∀ a b c u v z, H a u → H b v → am_mul Q e o a b c →
        am_mul Q e o u v z → H c z) ∧
      ∀ a, complexRow Q e a → ∃ r s, H a r ∧ am_mul Q e o r r s ∧ am_mul Q e o r s a := by
  rintro ⟨H,unit,mult,lift⟩
  obtain ⟨x,y,xx,xy,ne⟩ := pz_phase w
  exact pz_cycle xx xy ne unit mult (lift x (rw_line.mpr (ad_axis w xx)))

/-- The paired description is internal. No second type or comparison
    of the real lines occurs in these claims. -/
def pz_description (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop) :=
  (∀ c, oppositeTotal Q e K c ↔ complexRow Q e c) ∧
  (∀ a b, realRow Q e a → realRow Q e b →
    ∃ x, complexRow Q e x ∧ pz_coord Q e o i a b x) ∧
  (∀ x, complexRow Q e x → ∃ a b, realRow Q e a ∧ realRow Q e b ∧ pz_coord Q e o i a b x) ∧
  (∀ x y a b c d, realRow Q e a → realRow Q e b → realRow Q e c → realRow Q e d →
    pz_coord Q e o i a b x → pz_coord Q e o i c d y →
    (SameRow Q x y ↔ SameRow Q a c ∧ SameRow Q b d)) ∧
  (∀ c, (∃ x, K x e c) ↔ pz_cube Q e o c) ∧
  (∀ c, (∃ x, L x e c) ↔ pz_cube Q e o c) ∧
  (stableColumn Q e K ↔ singleReturn Q e K) ∧
  (singleReturn Q e K ↔ ∀ a, complexRow Q e a → pz_cube Q e o a)

theorem pz_build (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (r : Concise.ContactInput.readings Q e K L) :
    pz_description Q e o i K L :=
  ⟨fun _ => pz_totals w r,fun _ _ => pz_encode w (ad_axis w ii),
    fun _ => pz_decode w en ii,fun _ _ _ _ _ _ => pz_pair_eq w en ii,
    fun _ => pz_column w r,fun _ => pz_partner_column w r,pz_stable w r,pz_single w r⟩

/-- The row input supplies the marks, both tables, and the internal
    descriptions. The result remains true after decoding and can be
    registered along every finite chain of the two readings. -/
theorem pz_return (h : rows Q) :
    let N := tl_missing (translateAll Q)
    ∃ e o n i K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧
      pz_description Q e o i K L ∧ pz_description N e o i K L ∧
      ∀ T, pure_chain K L (rows Q ∧ Equivalent Q N ∧ pz_description Q e o i K L ∧
        pz_description N e o i K L ∧ ∀ Z W, pure_chain K L Z W → (W ↔ Z)) T → T := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,_,_,_,ii,_⟩ := an_quarter w en
  have d := tl_decode h
  have r := tl_pair w
  have s := au_build w
  have a := pz_build w en ii r
  have b := pz_build (au_marked d w) ((d.sum _ _ _).mp en) (au_mul d ii) (tl_again w d r)
  exact ⟨e,o,n,i,_,_,rax_solution_iff.mpr s,r,en,ii,a,b,
    au_register _ ⟨h,d,a,b,fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

#print axioms pz_section
#print axioms pz_description
#print axioms pz_build
#print axioms pz_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
