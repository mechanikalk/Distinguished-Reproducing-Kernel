import CommonCriterion
import CommonSymmetry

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

namespace Common
open EdgeTest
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

/- The weaker, purely relational criterion also admits a single
   test on the intersection. It does not require a point permutation. -/
theorem relational (K : X → X → X → Prop) :
    EdgeDatum K e f o ↔ Reports K e o ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
      VisibleMotion (Shared K e) := by
  constructor
  · intro p
    obtain ⟨r,_,back⟩ := (EdgeTest.criterion K).mp p
    obtain ⟨U,tr⟩ := ActionFrame.report_trace (persistence.mp p).1
    have sc : Script (Links K) e U := ⟨tr.1,tr.2.1⟩
    have eq : Agree K (Shared K e) := fun x y z =>
      ⟨fun k _ s => (back _ s x y z).mp k,fun v => (back _ sc x y z).mpr (v U sc)⟩
    exact ⟨p.1,p.2.1,p.2.2.1,visible_along eq (visible_mirror r sc)⟩
  rintro ⟨h,t,g,D,⟨cover,move⟩,x,y,a,b,d,k,no⟩
  have r := EdgeTest.rebuild h g t
  have hits (U) (s : Script (Links K) e U) : ∃ z, Intersects (Links K) e U z := by
    rcases nonzero_input r.spine x with z|n
    · have ny : ¬ Origin (Links K) y := fun w =>
        no (((r.spine.pin z).trans (r.spine.pin w).symm) ▸ k)
      obtain ⟨_,da⟩ := cover.1 a
      obtain ⟨_,db⟩ := cover.1 b
      exact redo_hit r (((move d da db).mp k) U s) (.inl ny)
    exact redo_hit r (k U s) (.inl n)
  exact edge_solution.mpr (restore r (old_focus r h) hits)

theorem shared_agree (p : DatumTest K e f o) : Agree K (Shared K e) := by
  obtain ⟨r,_,_,back⟩ := (Common.criterion K).mp p
  obtain ⟨U,tr⟩ := ActionFrame.report_trace (Driven.active (Driven.solution_iff.mpr (solution.mp p).1)).1
  exact fun x y z => ⟨fun k _ s => (back _ s x y z).mp k,
    fun v => (back U ⟨tr.1,tr.2.1⟩ x y z).mpr (v U ⟨tr.1,tr.2.1⟩)⟩

theorem along (p : DatumTest K e f o) (a : Agree K L) : DatumTest L e f o := by
  obtain ⟨_,m⟩ := solution.mp p
  obtain ⟨d,de,df,move⟩ := m
  have h : Equivalent (Links K) (Links L) := fun x y => or_congr (a.edges x y) (a.edges y x)
  have prev := Driven.active (Driven.solution_iff.mpr (solution.mp p).1)
  have act := ActionFrame.again prev a
  have w : Driven.Persistent L e f o := by
    refine ⟨act.1,act.2.1,act.2.2.1,?_⟩
    intro U sc
    have before := ((Common.criterion K).mp p).2.2.2 U (script_along h.reverse sc)
    exact Driven.one_link sc (fun x y z =>
      (a x y z).symm.trans ((before x y z).trans (redo_along a e U x y z)))
  exact solution.mpr ⟨Driven.complete w,
    ⟨d.send,d.inj,d.onto,fun x y => (h x y).symm.trans ((d.respects x y).trans (h _ _))⟩,
    de,df,move⟩

/- A second application uses all tests based at the new table. -/
theorem again (p : DatumTest K e f o) :
    let S := Shared K e
    DatumTest S e f o ∧ Agree S (Shared S e) ∧
      VerifiedBit S (DatumTest S e f o) ∧
      VerifiedBit S (∀ L : X → X → X → Prop, DatumTest L e f o →
        DatumTest (Shared L e) e f o) := by
  intro S
  have q := Common.along p (shared_agree p)
  have r := ((Common.criterion S).mp q).1
  exact ⟨q,shared_agree q,(r.source.verified _).mpr q,
    (r.source.verified _).mpr (fun _ t => Common.along t (shared_agree t))⟩

theorem iterate (p : DatumTest K e f o) :
    ∃ A : Nat → X → X → X → Prop, A 0 = K ∧ ∀ n,
      A n.succ = Shared (A n) e ∧ Agree K (A n) ∧ DatumTest (A n) e f o ∧
      VerifiedBit (A n) (DatumTest (A n) e f o) := by
  let A : Nat → X → X → X → Prop := fun n =>
    Nat.rec (motive:=fun _ => X → X → X → Prop) K (fun _ L => Shared L e) n
  refine ⟨A,rfl,fun n => ⟨rfl,?_⟩⟩
  induction n with
  | zero => exact ⟨fun _ _ _ => Iff.rfl,p,(((Common.criterion K).mp p).1.source.verified _).mpr p⟩
  | succ n ih =>
    have t := Common.again ih.2.1
    exact ⟨fun x y z => (ih.1 x y z).trans (shared_agree ih.2.1 x y z),t.1,t.2.2.1⟩

#print axioms relational
#print axioms shared_agree
#print axioms along
#print axioms again
#print axioms iterate

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
