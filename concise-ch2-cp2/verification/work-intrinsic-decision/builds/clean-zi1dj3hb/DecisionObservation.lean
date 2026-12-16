import DecisionNorm
import DecisionStop
import DecisionMetric

/- Only the third mark and its incidence mate are used here. Whichever
   endpoint is observed, none of its finite samples can equal its limit. -/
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
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)

theorem third_norm (h : Three Q e f i) (sw : Sweep Q e) :
    ∃ z x, Numeral Q e f 3 z ∧ NormGraph Q e f x z := by
  have step := (orbit_sweep_norm_step h).mp sw
  have b := Basis.basic_of_three h
  obtain ⟨u,nu,add⟩ := b.numeral_add b.unit_number b.unit_number
  obtain ⟨v,nv,next⟩ := b.numeral_add b.unit_number nu
  obtain ⟨x,hit⟩ := step u v (step e u ⟨e,unit_norm h⟩ add) next
  exact ⟨v,x,nv,hit⟩

theorem contact_outside (h : Three Q e f i) (num : Numeral Q e f 3 z)
    (nx : NormGraph Q e f x z) :
    ∃ y, Radial Q e y ∧ Q x y ∧ (PointReached Q e f i x ∨ PointReached Q e f i y) ∧
      ∀ C, ¬ PointEncoded Q e f i C x ∧ ¬ PointEncoded Q e f i C y := by
  have b := Basis.basic_of_three h
  obtain ⟨_,p,r,pr,test⟩ := h.ground
  have rx := Seed.norm_input nx
  have nz : ¬ Origin Q x := fun ox => h.mark_nonzero (show PositiveMark Q e f z from
    ⟨2,num⟩) ((norm_origin h nx).mpr ox)
  obtain ⟨y,ry,xy⟩ := p.radial_hit r pr rx nz
  have mate : Mate Q e y x := ⟨ry,rx,.inr ((h.symmetric x y).mp xy)⟩
  exact ⟨y,ry,xy,test.hit x y rx ry xy,fun _ =>
    ⟨fun enc => outside_codes h num nx _ (Basis.sound b enc),
     fun enc => outside_codes h num nx _ (Basis.mate_label b (Basis.sound b enc) mate)⟩⟩

theorem live_nonsample (h : Three Q e f i) (num : Numeral Q e f 3 z)
    (nx : NormGraph Q e f x z) :
    ∃ y U, PointRapidTo Q e f i U y ∧ (∀ C, ¬ PointEncoded Q e f i C y) ∧
      (∀ n, U n ≠ y) := by
  obtain ⟨v,_,_,hit,out⟩ := contact_outside h num nx
  have seen : ∃ y, PointReached Q e f i y ∧ ∀ C, ¬ PointEncoded Q e f i C y :=
    hit.elim (fun t => ⟨x,t,fun C => (out C).1⟩) (fun t => ⟨v,t,fun C => (out C).2⟩)
  obtain ⟨y,⟨U,live⟩,none⟩ := seen
  obtain ⟨C,enc,_⟩ := live.1
  exact ⟨y,U,live,none,fun n eq => none (C n) (eq ▸ enc n)⟩

theorem third_wlpo (h : Three Q e f i) (num : Numeral Q e f 3 z)
    (nx : NormGraph Q e f x z) (bits : Nat → Bool) :
    (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) := by
  obtain ⟨_,_,live,_,apart⟩ := live_nonsample h num nx
  exact limit_wlpo h live apart bits

theorem sweep_wlpo (h : Three Q e f i) (sw : Sweep Q e) (bits : Nat → Bool) :
    (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) := by
  obtain ⟨_,_,num,nx⟩ := third_norm h sw
  exact third_wlpo h num nx bits

theorem realization_wlpo (w : WholeComparison K) (g : RealizesKernel Q e f i K)
    (bits : Nat → Bool) : (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) :=
  sweep_wlpo g.1 (realized_sweep w g) bits

#print axioms third_norm
#print axioms contact_outside
#print axioms live_nonsample
#print axioms third_wlpo
#print axioms sweep_wlpo
#print axioms realization_wlpo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
