import EdgeDatum

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

theorem along (p : EdgeDatum K e f o) (a : Agree K L) : EdgeDatum L e f o := by
  have s := ActionFrame.again (Driven.active (persistence.mp p)) a
  have h : Equivalent (Links L) (Links K) :=
    fun x y => (or_congr (a.edges x y) (a.edges y x)).symm
  have b := (prior_iff s.2.2.1).mpr ⟨s.1,s.2.1⟩
  exact ⟨b.1,b.2,s.2.2.1,fun U sc =>
    visible_along (redo_along a e U) (p.2.2.2 U (script_along h sc))⟩

/- All responses have a common motion and even a common witness
   to the change of one input. Neither is part of the test. -/
theorem uniform_motion (p : EdgeDatum K e f o) :
    ∃ D x y a b, D x y ∧ ∀ L, Agree K L →
      Corresponds D L L ∧ L x a b ∧ ¬ L y a b := by
  obtain ⟨U,tr⟩ := ActionFrame.report_trace (persistence.mp p).1
  have r := ((EdgeTest.criterion K).mp p).1
  obtain ⟨D,⟨c,m⟩,x,y,a,b,d,k,no⟩ :=
    visible_mirror r (U:=U) ⟨tr.1,tr.2.1⟩
  refine ⟨D,x,y,a,b,d,fun L eq => ⟨⟨c,?_⟩,(eq x a b).mp k,fun v => no ((eq y a b).mpr v)⟩⟩
  intro i j k u v w di dj dk
  exact (eq i j k).symm.trans ((m di dj dk).trans (eq u v w))

theorem step (p : EdgeDatum K e f o) (sc : Script (Links K) e U) :
    let S := Redo K e U
    Agree K S ∧ EdgeDatum S e f o ∧ Script (Links S) e U ∧
      VerifiedBit S (EdgeDatum S e f o) := by
  have eq := ((EdgeTest.criterion K).mp p).2.2 U sc
  have b := along p eq
  have same : Equivalent (Links K) (Links (Redo K e U)) :=
    fun x y => or_congr (eq.edges x y) (eq.edges y x)
  have src := ((EdgeTest.criterion _).mp b).1.source
  exact ⟨eq,b,script_along same sc,(src.verified _).mpr b⟩

theorem iterate (p : EdgeDatum K e f o) (A : Nat → X → X → X → Prop)
    (start : Agree K (A 0))
    (run : ∀ n, ∃ U, Script (Links (A n)) e U ∧
      Agree (Redo (A n) e U) (A (Nat.succ n))) (n : Nat) :
    Agree K (A n) ∧ EdgeDatum (A n) e f o ∧ Conditions (A n) e f o ∧
      VerifiedBit (A n) (EdgeDatum (A n) e f o) ∧
      VerifiedBit (A n) (∀ L : X → X → X → Prop, EdgeDatum L e f o →
        ∀ U, Script (Links L) e U → EdgeDatum (Redo L e U) e f o) := by
  obtain ⟨eq,f,c,_⟩ := Driven.iterate (feedback.mp p) A start run n
  have b := feedback.mpr f
  have src := (active_frame.mp (Driven.active (Driven.feedback_iff.mp f))).1
  exact ⟨eq,b,c,(src.verified _).mpr b,(src.verified _).mpr (fun _ h _ s => (EdgeTest.step h s).2.1)⟩

/- The same script actually runs indefinitely. The recurrence is on
   relations, without selecting a function for any of their cells. -/
theorem repeats (p : EdgeDatum K e f o) (sc : Script (Links K) e U) :
    ∃ A : Nat → X → X → X → Prop, A 0 = K ∧ ∀ n,
      A n.succ = Redo (A n) e U ∧ Script (Links (A n)) e U ∧ Agree K (A n) ∧
        EdgeDatum (A n) e f o := by
  let A : Nat → X → X → X → Prop := fun n => Nat.rec (motive:=fun _ => X → X → X → Prop) K (fun _ L => Redo L e U) n
  refine ⟨A,rfl,fun n => ⟨rfl,?_⟩⟩
  induction n with
  | zero => exact ⟨sc,fun _ _ _ => Iff.rfl,p⟩
  | succ n ih =>
    obtain ⟨eq,next,again,_⟩ := EdgeTest.step ih.2.2 ih.1
    exact ⟨again,fun x y z => (ih.2.1 x y z).trans (eq x y z),next⟩


/- Recover the rule that constructed the global exchange and the rule
   for transporting reports from the very same solution. -/
theorem records (p : EdgeDatum K e f o) :
    VerifiedBit K (∀ (L : X → X → X → Prop) (i j t : X), Reports L i t →
      OrbitEquation L i j t → (LocalEdges L i j ↔ RawSwap L i j)) ∧
    VerifiedBit K (∀ (L : X → X → X → Prop) (i j t : X), EdgeDatum L i j t →
      ∀ U, Movable L i U → MotionTest.Trace (Links L) i U) ∧
    VerifiedBit K (∀ (L : X → X → X → Prop) (i j t : X), EdgeDatum L i j t →
      ∀ U, Script (Links L) i U → EdgeDatum (Redo L i U) i j t) := by
  have src := ((EdgeTest.criterion K).mp p).1.source
  exact ⟨(src.verified _).mpr (fun _ _ _ _ => local_iff),
    (src.verified _).mpr (fun L _ _ _ h _ => paired ((EdgeTest.criterion L).mp h).1),
    (src.verified _).mpr (fun _ _ _ _ h _ s => (EdgeTest.step h s).2.1)⟩

#print axioms along
#print axioms uniform_motion
#print axioms step
#print axioms iterate
#print axioms repeats
#print axioms records

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
