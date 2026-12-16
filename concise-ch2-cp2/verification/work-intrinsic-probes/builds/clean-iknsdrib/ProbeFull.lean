import ProbeCombine
import ProbeInterval
import ProbeUnpack
import ProbePackSpeed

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

/- A completeness criterion restricted to one bounded real interval.
   Use four compressed streams, decode them at the common indices,
   and pass back to the input stream by cofinality. -/
def IntervalEnds (Q : X → X → Prop) (e f i : X) :=
  ∀ A : Nat → Fr, (∀ n, inside (A n)) → RapidCode Q e f (fun n => (A n).code) →
    ∃ x, Flow.Tends Q e f i (fun n => (A n).code) x

theorem packed_end (h : Three Q e f i) (sw : Sweep Q e) (good : IntervalEnds Q e f i)
    {C : Nat → GaussianCode} (fast : RapidCode Q e f C) :
    ∃ x, Flow.Tends Q e f i (fun n => C (idx n)) x := by
  have m := mobile_of_sweep h sw
  have p := cap_pos (C 0)
  have piece {j : GaussianCode → Nat} (bound : ∀ n, inside (packed p C j n))
      (rate : RapidCode Q e f (fun n => (packed p C j n).code)) :
      Lands Q e f (fun n => PointEncoded Q e f i (packed p C j n).code) := by
    obtain ⟨_,limit⟩ := good _ bound rate
    exact lands_code h m rate limit
  obtain ⟨a,b,c,d⟩ := pack_speed h fast p
  have all := packed_inside h fast
  have x1 := piece (j:=fun c => (integer_pair (.lit c.re)).1) (fun n => (all n).1) a
  have x2 := piece (j:=fun c => (integer_pair (.lit c.re)).2) (fun n => (all n).2.1) b
  have y1 := piece (j:=fun c => (integer_pair (.lit c.im)).1) (fun n => (all n).2.2.1) c
  have y2 := piece (j:=fun c => (integer_pair (.lit c.im)).2) (fun n => (all n).2.2.2) d
  obtain ⟨s,hs⟩ := CodeDraw.number h (4*Bounds.cap (C 0))
  have sc := Lands.constant m (finite_number h m hs)
  have im := Lands.constant m (expr_finite m (Basis.intrinsic_iff.mpr h).turning (a:=.imag) rfl)
  have re := Lands.mul h m sc (Lands.sub h m x1 x2)
  have iy := Lands.mul h m im (Lands.mul h m sc (Lands.sub h m y1 y2))
  apply code_endpoint h
  apply Lands.map (Lands.add h m re iy)
  rintro n _ ⟨_,_,⟨_,_,rfl,⟨_,_,ex1,ex2,subx⟩,rx⟩,
    ⟨_,_,rfl,⟨_,_,rfl,⟨_,_,ey1,ey2,suby⟩,ry⟩,iv⟩,add⟩
  exact unpack h p (c:=C (idx n)) hs ex1 ex2 ey1 ey2 subx suby rx ry iv add

theorem interval_iff (h : Three Q e f i) (sw : Sweep Q e) :
    Basis.Full Q e f i ↔ IntervalEnds Q e f i := by
  refine ⟨fun a _ _ speed => full_ends a ((Flow.speed_iff h).mp speed),?_⟩
  intro good
  apply (full_iff_ends h sw).mpr
  intro C fast
  have rapid := (Flow.speed_iff h).mpr fast
  obtain ⟨_,lim⟩ := packed_end h sw good rapid
  exact ⟨_,cofinal_end h (mobile_of_sweep h sw) rapid idx_ge lim⟩

theorem three_columns_full (h : Three Q e f i) (sw : Sweep Q e)
    (a : Column Q e f i 0) (b : Column Q e f i 1) (c : Column Q e f i 2) :
    Basis.Full Q e f i :=
  (interval_iff h sw).mpr (interval_limit h sw a b c)

#print axioms IntervalEnds
#print axioms packed_end
#print axioms interval_iff
#print axioms three_columns_full
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
