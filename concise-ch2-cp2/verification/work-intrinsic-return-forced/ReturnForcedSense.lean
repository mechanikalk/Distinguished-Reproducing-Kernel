import ReturnForcedRay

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


variable {P R U V A B C T W : X → X → Prop}


/-- Two oriented comparisons agree under every paired displacement
    of their second endpoints. -/
def fj_sense (Q : X → X → Prop) (x y u v : X) :=
  ∀ {P R : X → X → Prop} {s t : X}, sc_pair Q P R → P y s → P v t → (Q x s ↔ Q u t)

theorem fj_read (h : fj_sense Q x y u v) : Q x y ↔ Q u v :=
  h (sc_refl Q) rfl rfl

theorem fj_reverse_sense (h : fj_sense Q x y u v) : fj_sense Q u v x y :=
  fun p vs yt => (h p yt vs).symm

theorem fj_trans (h : fj_sense Q x y u v) (j : fj_sense Q u v a b) :
    fj_sense Q x y a b := by
  intro P R s t p ys bt
  obtain ⟨r,vr⟩ := p.1.1 v
  exact (h p ys vr).trans (j p vr bt)

theorem fj_transpose (sym : ∀ a b, Q a b → Q b a) (h : fj_sense Q x y u v) :
    fj_sense Q y x v u := by
  intro P R s t p xs ut
  obtain ⟨a,ay⟩ := p.2.1.2.1 y
  obtain ⟨b,bv⟩ := p.2.1.2.1 v
  have d := rb_shift_back (sc_swap sym p)
  have l := (p.2.2 xs ay).symm.trans ((h d ay bv).trans (p.2.2 ut bv))
  exact ⟨fun r => sym _ _ (l.mp (sym _ _ r)),fun r => sym _ _ (l.mpr (sym _ _ r))⟩

theorem fj_probe (sym : ∀ a b, Q a b → Q b a)
    (r : Same Q y x u) (al : Aligned Q y z) : Q x z ↔ Q u z := by
  obtain ⟨a,ra,row⟩ := al
  have hi (b : X) : Q b a ↔ Q b z :=
    ⟨fun h => sym _ _ ((row b).mp (sym _ _ h)),fun h => sym _ _ ((row b).mpr (sym _ _ h))⟩
  exact (hi x).symm.trans ((r a ra).trans (hi u))

theorem fj_same_sense (sym : ∀ a b, Q a b → Q b a) (r : Same Q y x u) :
    fj_sense Q x y u y := by
  intro P R s t p ys yt
  exact (fj_probe sym r (p.1.aligned ys)).trans
    ⟨fun a => sym _ _ ((sc_row p ys yt u).mp (sym _ _ a)),
     fun a => sym _ _ ((sc_row p ys yt u).mpr (sym _ _ a))⟩

theorem fj_at (g : fj_base Q e o M) (ny : ¬ Origin Q y) (x u : X) :
    fj_sense Q x y u y ↔ Same Q y x u := by
  refine ⟨?_,fj_same_sense g.1⟩
  intro h t rt
  rcases (fj_classify g t).2 with rfl|⟨b,tb⟩
  · have z := (fj_origin g).1
    exact ⟨fun a => (z _ (g.1 _ _ a)).elim,fun a => (z _ (g.1 _ _ a)).elim⟩
  obtain ⟨_,_,p,yt⟩ := fj_access g ny (fun q => q _ tb) ⟨t,rt,fun _ => Iff.rfl⟩
  exact h p yt yt

theorem fj_both_zero (sym : ∀ a b, Q a b → Q b a) (zy : Origin Q y)
    (zv : Origin Q v) (x u : X) : fj_sense Q x y u v := by
  intro P R s t p ys vt
  exact ⟨fun h => ((sc_origin p ys).mp zy _ (sym _ _ h)).elim,
    fun h => ((sc_origin p vt).mp zv _ (sym _ _ h)).elim⟩

#print axioms fj_sense
#print axioms fj_read
#print axioms fj_reverse_sense
#print axioms fj_trans
#print axioms fj_transpose
#print axioms fj_probe
#print axioms fj_same_sense
#print axioms fj_at
#print axioms fj_both_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
