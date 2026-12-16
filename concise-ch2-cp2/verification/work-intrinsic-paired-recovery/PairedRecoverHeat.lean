import PairedRecoverSplit
import PositiveExamples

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

/-- The thermal response is needed only at the complementary
    radius associated with a skew output. -/
theorem pr_heat_cycle (r : ReturnsAt K e f o)
    (ad : Adjoint (Links K) e f i j) (sign : Plus (Links K) e f i j o)
    (ij : Times (Links K) e f i j c)
    (xx : Projective.pairing (Links K) e x x l) (el : Plus (Links K) e f e l c)
    {n m : Nat} (heat : Temperature.Response K e f x (n+n+1) (m+m) w) :
    ordered_cycle K := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have nc := norm_sum_live p (unit_square p) (diagonal_square p anc xx) p.unit el
  have ni := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ij) nc).1
  obtain ⟨_,_,cell,_⟩ := Release.rises r x
  have mid := (ordered_heat_cell r cell).mpr (joint_closure_root r cell heat)
  obtain ⟨b,sb,bb⟩ := (ordered_heat_point r xx el).mp mid
  obtain ⟨u,v,h⟩ := (RankTest.normalizable p ab ad sign ni ij).mpr
    ⟨b,norm_square_fixed p sb,bb⟩
  exact (ordered_cycle_iff r).mpr ((Cycle.roots r).mp ⟨u,v,(Cycle.output_iff r).mpr h⟩)

/-- Locate a sufficient test point before asking for a thermal response.
    It is built from a transposed pair with different outputs. -/
theorem pr_heat_sample (r : ReturnsAt K e f o)
    (asym : ∃ x y u v, K x y u ∧ K y x v ∧ u≠v) :
    let Q := Links K
    ∃ i j c l x d, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
      Projective.pairing Q e x x l ∧ Plus Q e f e l c ∧ K x x d ∧
      (∀ (n m : Nat) (w : X), Temperature.Response K e f x (n+n+1) (m+m) w → ordered_cycle K) ∧
      (∀ y t u, K y y t → K t t u → K d e u → ordered_cycle K) := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨i,j,c,l,ad,sign,ij,sl,el⟩ := positive_large r asym
  obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sl
  obtain ⟨d,_,cell,_⟩ := Release.rises r x
  refine ⟨i,j,c,l,x,d,ad,sign,ij,xx,el,cell,fun _ _ _ =>
    pr_heat_cycle r ad sign ij xx el,?_⟩
  intro y t u yy tt de
  obtain ⟨w,h⟩ := (positive_heat_iff r cell).mp ⟨y,t,u,yy,tt,de⟩
  exact pr_heat_cycle r ad sign ij xx el (n:=1) (m:=1) h

/-- The designated sample can fail every odd/even response at once
    despite a positive reproducing mixture, expansion and exact return. -/
theorem pr_heat_miss :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o x d : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ Expands K K ∧ History.Continues K e f o ∧
      positive_return K e f ∧ (∃ a b u v, K a b u ∧ K b a v ∧ u≠v) ∧
      ¬ ordered_cycle K ∧ K x x d ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f x (n+n+1) (m+m) w) ∧
      (¬ ∃ y t u, K y y t ∧ K t t u ∧ K d e u) ∧ ¬ pr_repeat (Links K) e := by
  obtain ⟨X,K,e,f,o,r,uniq,grow,cont,pos,four,fail,_⟩ :=
    Concise.FieldModel.PositiveExamples.positive_example_twist
  have asym := positive_asymmetric r four
  obtain ⟨_,_,_,_,x,d,_,_,_,_,_,cell,h,g⟩ := pr_heat_sample r asym
  refine ⟨X,K,e,f,o,x,d,r,uniq,grow,cont,pos,asym,fail,cell,
    fun n m w q => fail (h n m w q),?_,?_⟩
  · rintro ⟨y,t,u,yy,tt,de⟩
    exact fail (g y t u yy tt de)
  intro test
  have hist := contact_repeat_roots r (pr_local r.spine test)
  exact fail ((script_sign_classify r).mp hist).1

#print axioms pr_heat_cycle
#print axioms pr_heat_sample
#print axioms pr_heat_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
