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

/-- Two forward actions carry positive comparisons and return a
chosen mark. Only their composite is required to preserve directions.
The two relations need not be converses. -/
def pmv_turn (Q D : X → X → Prop) (x y : X) :=
  D x y ∧ (∀ a, ∃ b, D b a) ∧
  (∀ {a b c d}, D a c → D b d → Q a b → Q c d) ∧
  ∃ B, B y x ∧ (∀ a, ∃ b, B a b) ∧
    (∀ {a b c d}, B a c → B b d → Q a b → Q c d) ∧
    LineMotion Q (Chain D B)

theorem pmv_turn_of (d : Bridge Q Q D) (xy : D x y) : pmv_turn Q D x y := by
  refine ⟨xy,d.right,fun ac bd => (d.edge ac bd).mp,
    Reverse D,xy,d.right,fun ac bd => (d.edge ac bd).mpr,?_,?_,?_⟩
  · intro a
    obtain ⟨b,ab⟩ := d.left a
    exact ⟨a,b,ab,ab⟩
  · intro a
    obtain ⟨b,ab⟩ := d.left a
    exact ⟨a,b,ab,ab⟩
  rintro a b ⟨c,ac,bc⟩ k
  exact fc_aligned (d.flip.same_row ac bc)

/-- The one specified return at the marked point suffices to
establish that a live mark has a live preimage. -/
theorem pmv_live (h : pmv_turn Q D x y) (ny : ¬ Origin Q y) : ¬ Origin Q x := by
  obtain ⟨_,_,_,B,yx,tot,pos,_⟩ := h
  intro zero
  apply ny
  intro t yt
  obtain ⟨u,tu⟩ := tot t
  exact zero _ (pos yx tu yt)

/-- All comparisons are reflected by the turn once the forward
motions cover the axis. This uses the returned directions and does
not identify the two actions as inverse permutations. -/
theorem pmv_bridge (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (h : pmv_turn Q D x y) : Bridge Q Q D := by
  obtain ⟨_,onto,pos,B,_,tot,back,line⟩ := h
  have p : pmv_pair Q (Chain D B) (Chain D B) :=
    ⟨line,line,fun ⟨_,l,r⟩ ⟨_,s,t⟩ q => back r t (pos l s q)⟩
  have both := pmv_reflect sym axes outside p
  refine ⟨?_,onto,?_⟩
  · intro a
    obtain ⟨_,b,ab,_⟩ := line.1 a
    exact ⟨b,ab⟩
  intro a b c d ac bd
  obtain ⟨u,cu⟩ := tot c
  obtain ⟨v,dv⟩ := tot d
  have au : Chain D B a u := ⟨c,ac,cu⟩
  have bv : Chain D B b v := ⟨d,bd,dv⟩
  exact ⟨pos ac bd,fun cd => (both.2.2 au bv).mpr (back cu dv cd)⟩


/-- Without asking for a single reflected reading, recover the transverse
bridge and simultaneously upgrade all the paired radial trials. -/
theorem cpx_reflect (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D) :
    (∀ V a b, pmv_turn Q V a b → Bridge Q Q V) ∧ rg_keep Q e o D := by
  have out := ge_off sym (pmv_live d (ex_live_e sym step)) q
  refine ⟨fun _ _ _ => pmv_bridge sym (pmv_axis r) out,?_⟩
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,k⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_reflect sym (pmv_axis r) out p,k⟩

#print axioms pmv_keep
#print axioms pmv_axis
#print axioms pmv_keep_of
#print axioms pmv_turn
#print axioms pmv_turn_of
#print axioms pmv_live
#print axioms pmv_bridge
#print axioms cpx_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
