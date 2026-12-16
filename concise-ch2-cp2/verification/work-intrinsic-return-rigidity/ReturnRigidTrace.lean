import ReturnRigidRadial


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

/-- Follow the diagonal starting from the isolated point. This is a
    graph of a sequence so that no choice of representatives is needed. -/
def rr_trace (K : X → X → X → Prop) (o : X) : Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun x => x=o)
    (fun _ S y => ∃ x, S x ∧ K x x y)

theorem rr_value (g : ir_base Q e o) (c : sc_cycle Q e o) (n : Nat) :
    let T := rr_trace (Dual Q e true) o n
    ∃ x, T x ∧ ∀ y, T y → y=x := by
  intro T
  unfold T
  induction n with
  | zero => exact ⟨o,rfl,fun _ h => h⟩
  | succ n ih =>
    obtain ⟨x,hx,only⟩ := ih
    obtain ⟨y,_,xy,pin⟩ := (ir_read g c).2 x x
    refine ⟨y,⟨x,hx,xy⟩,?_⟩
    rintro z ⟨u,hu,uz⟩
    have ux := only _ hu
    subst u
    exact pin _ uz

/-- Transfer the one-step bound through separation of incidence rows. -/
theorem rr_advance (k : ir_table K) (n : Nat) (xx : K x x y)
    (top : ∀ a, Growth.Stage K n a → Range.Precedes K a x) :
    ∀ b, Growth.Stage K (n+1) b → Range.Precedes K b y := by
  obtain ⟨Y,R,G,E,F,O,d,_,st,_,kr⟩ := ir_present k
  have r := (sx_dual st).1
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,yv⟩ := d.left y
  intro b hb
  obtain ⟨w,bw⟩ := d.left b
  apply (ir_precedes_map d kr bw yv).mpr
  apply (Range.transport r ((kr xu xu yv).mp xx)
    (S:=Growth.Stage (Dual R E true) n)).mpr _ w ((ir_stage_map d kr (n+1) bw).mp hb)
  intro a ha
  obtain ⟨t,ta⟩ := d.right a
  exact (ir_precedes_map d kr ta xu).mp (top t ((ir_stage_map d kr n ta).mpr ha))

theorem rr_max (k : ir_table K) (z : Origin (Links K) o) (n : Nat)
    (hx : rr_trace K o n x) :
    Growth.Stage K n x ∧ ∀ a, Growth.Stage K n a → Range.Precedes K a x := by
  induction n generalizing x with
  | zero =>
    change x=o at hx
    subst x
    exact ⟨z,fun a ha => ((rg_radial k).2.2.2.1 a).mp ha o⟩
  | succ n ih =>
    obtain ⟨y,hy,yy⟩ := hx
    obtain ⟨sy,top⟩ := ih hy
    exact ⟨.inr ⟨y,y,sy,sy,yy⟩,rr_advance k n yy top⟩

theorem rr_outside (k : ir_table K) (z : Origin (Links K) o) (n : Nat)
    (hx : rr_trace K o (n+1) x) : ¬ Range.Hull K (Growth.Stage K n) x := by
  obtain ⟨y,hy,yy⟩ := hx
  obtain ⟨_,top⟩ := rr_max k z n hy
  obtain ⟨_,chain,rise,_⟩ := rg_radial k
  rintro ⟨a,sa,xa⟩
  exact (rise y x yy).2 (chain x a y xa (top a sa))

#print axioms rr_trace
#print axioms rr_value
#print axioms rr_advance
#print axioms rr_max
#print axioms rr_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
