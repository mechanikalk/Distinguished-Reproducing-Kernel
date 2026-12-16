import ProbeBase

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Evaluate a relation-valued sequence without choosing its values.
   The graph supplies some legal radial point at each numeral and every
   graph value satisfies the requested predicate. -/
def Lands (Q : X → X → Prop) (e f : X) (P : Nat → X → Prop) :=
  ∃ (U : X → X → Prop) (x : X), Continuity.Finite Q e f x ∧ Flow.End Q e U x ∧
    ∀ {n j}, Numeral Q e f n j →
      (∃ y, U j y ∧ Radial Q e y) ∧ ∀ y, U j y → P n y

variable {P R' S : Nat → X → Prop} {C : Nat → GaussianCode}

theorem Lands.constant (m : Mobile Q e f i) (fx : Continuity.Finite Q e f x) :
    Lands Q e f (fun _ y => y=x) :=
  ⟨fun _ y => y=x,x,fx,fun _ _ => ⟨e,m.panel.mark_unit,fun _ _ _ _ eq => .inl eq⟩,
    fun _ => ⟨⟨x,rfl,finite_axis fx⟩,fun _ z => z⟩⟩

theorem Lands.map (d : Lands Q e f P) (v : ∀ {n x}, P n x → S n x) : Lands Q e f S := by
  obtain ⟨U,x,fx,lim,g⟩ := d
  exact ⟨U,x,fx,lim,fun nj => ⟨(g nj).1,fun _ t => v ((g nj).2 _ t)⟩⟩

theorem lands_code (h : Three Q e f i) (m : Mobile Q e f i) (fast : RapidCode Q e f C)
    (lim : Flow.Tends Q e f i C x) : Lands Q e f (fun n => PointEncoded Q e f i (C n)) := by
  obtain ⟨U,pr,tag⟩ := trace_of_stream h C
  have good : Flow.At Q e i U x :=
    ⟨pr,(Flow.Indexed.fast_iff h tag).mpr fast,(Flow.Indexed.end_iff h tag x).mpr lim⟩
  have samples (j : X) (mj : Projective.Mark Q e j) : ∃ y, U j y := by
    obtain ⟨n,num⟩ := (mark_iff_numeral h _).mp mj
    obtain ⟨_,c⟩ := encode h (C n)
    exact ⟨_,(tag num _).mpr c⟩
  have turn := (Basis.intrinsic_iff.mpr h).turning
  refine ⟨U,x,param_finite m turn (.inl good) samples,good.2.2,?_⟩
  intro n j nj
  obtain ⟨u,c⟩ := encode h (C n)
  exact ⟨⟨u,(tag nj u).mpr c,((Form.at_code h).mpr c).axis⟩,fun y => (tag nj y).mp⟩

theorem code_endpoint (h : Three Q e f i)
    (d : Lands Q e f (fun n => PointEncoded Q e f i (C n))) :
    ∃ x, Flow.Tends Q e f i C x := by
  obtain ⟨U,x,_,lim,g⟩ := d
  have tag : Flow.Indexed Q e f i C U := by
    intro n j nj y
    refine ⟨(g nj).2 y,?_⟩
    intro enc
    obtain ⟨z,uz,_⟩ := (g nj).1
    exact h.code_unique ((g nj).2 z uz) enc ▸ uz
  exact ⟨x,(Flow.Indexed.end_iff h tag x).mp lim⟩

theorem finite_number (h : Three Q e f i) (m : Mobile Q e f i)
    {n : Nat} (num : Numeral Q e f n x) : Continuity.Finite Q e f x := by
  have turn := (Basis.intrinsic_iff.mpr h).turning
  induction n generalizing x with
  | zero => exact expr_finite m turn (a:=.zero) num
  | succ n ih =>
    obtain ⟨_,prev,add⟩ := num
    exact finite_add m (ih prev) (expr_finite m turn (a:=.unit) rfl) add

#print axioms Lands
#print axioms Lands.constant
#print axioms Lands.map
#print axioms lands_code
#print axioms code_endpoint
#print axioms finite_number
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
