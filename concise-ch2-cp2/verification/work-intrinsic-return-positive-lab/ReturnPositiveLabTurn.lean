import ReturnPositiveLabDatum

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

/-- Use forward actions in both types of turn as well as the
radial trial. The displacement rule is unchanged. -/
def pmv_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Q x e → ∃ a D, pmv_turn Q D x a ∧ Aligned Q e a) ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧
    (∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) ∧ pmv_keep Q e o D

theorem pmv_frame_exact : pmv_frame Q e o M ↔ pmv_base Q e o M := by
  constructor
  · rintro ⟨sym,step,loc,f,D,q,d,seen,r⟩
    have out := ge_off sym (pmv_live d (ex_live_e sym step)) q
    have upgrade : ∀ D a b, pmv_turn Q D a b → Bridge Q Q D :=
      fun _ _ _ => pmv_bridge sym (pmv_axis r) out
    refine ⟨sym,step,?_,f,D,q,upgrade _ _ _ d,d.1,seen,r⟩
    intro x xe
    obtain ⟨a,H,p,ea⟩ := loc x xe
    exact ⟨a,H,upgrade _ _ _ p,p.1,ea⟩
  rintro ⟨sym,step,loc,f,D,q,d,fe,seen,r⟩
  refine ⟨sym,step,?_,f,D,q,pmv_turn_of d fe,seen,r⟩
  intro x xe
  obtain ⟨a,H,p,xa,ea⟩ := loc x xe
  exact ⟨a,H,pmv_turn_of p xa,ea⟩

def pmv_input (Q : X → X → Prop) :=
  (∀ D H, pmv_pair Q D D → pmv_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
  ∃ e o M, pmv_frame Q e o M ∧ rg_recur Q M

theorem pmv_input_exact : pmv_input Q ↔ rdr_datum Q := by
  apply Iff.trans _ pmv_exact
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨e,o,M,h,r⟩
    exact ⟨e,o,M,pmv_frame_exact.mp h,r⟩
  rintro ⟨e,o,M,h,r⟩
  exact ⟨e,o,M,pmv_frame_exact.mpr h,r⟩

theorem pmv_input_solution : pmv_input Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  pmv_input_exact.trans rdr_solution

theorem pmv_input_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      ((∀ D H, pmv_pair Q D D → pmv_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧ ∃ o M, pmv_frame Q e o M ∧ rg_recur Q M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply pmv_equation.trans
  apply and_congr _ Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨o,M,h,r⟩
    exact ⟨o,M,pmv_frame_exact.mpr h,r⟩
  rintro ⟨o,M,h,r⟩
  exact ⟨o,M,pmv_frame_exact.mp h,r⟩


#print axioms pmv_turn
#print axioms pmv_turn_of
#print axioms pmv_live
#print axioms pmv_bridge
#print axioms pmv_frame
#print axioms pmv_frame_exact
#print axioms pmv_input
#print axioms pmv_input_exact
#print axioms pmv_input_solution
#print axioms pmv_input_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
