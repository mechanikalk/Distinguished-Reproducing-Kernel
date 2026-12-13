import NativeContinuityProduct
import NativeContinuityExpr

/-! Every endpoint with a sample at each mark is bounded by a positive ratio. A single term from a unit tail suffices. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

open Flow (Parameter)
variable (turn : Basis.Turning Q e f i)

omit m in
theorem finite_axis (fx : Finite Q e f x) : Radial Q e x := by
  obtain ⟨_,_,_,_,n,_⟩ := fx
  exact norm_input n

theorem param_end (h : Parameter Q e i U x) : End Q e U x := by
  rcases h with run|⟨_,k⟩
  · exact run.2.2
  · exact fun _ _ => ⟨e,m.panel.mark_unit,fun j mj _ _ g => .inl ((k j mj _).mp g)⟩

include turn in
theorem param_finite (h : Parameter Q e i U x) (samples : ∀ j, Mark Q e j → ∃ u, U j u) :
    Finite Q e f x := by
  rcases h with ⟨⟨Y,z,step,read,d⟩,_,lim⟩|⟨o|rfl,_⟩
  · obtain ⟨j,mj,test⟩ := take_sample m (at_end lim (pos_unit m))
    obtain ⟨u,t⟩ := samples j mj
    obtain ⟨_,_,value⟩ := (d j u).mp t
    exact finite_near m (expr_finite m turn value) (pos_unit m)
      (ball_reverse m (pos_unit m) (test _ t))
  · exact ⟨_,pos_unit m,bound_zero m o (pos_unit m)⟩
  · exact ⟨_,pos_unit m,bound_exact m
      ⟨_,m.panel.moves.conj_unit m.panel.reflection,m.panel.moves.one_times (.inl rfl)⟩⟩

theorem star_end (p : Relabel Q Q) (pe : p.send e=e) (hx : End Q e U x)
    (cx : Conjugate Q e f (p.send x) y) :
    End Q e (fun j w => ∃ u, U j u ∧ Conjugate Q e f (p.send u) w) y := by
  intro t ht
  apply tail_map (at_end hx ht)
  rintro _ _ tail _ ⟨_,val,conj⟩
  exact star_ball m ht (map_ball m p pe ht (tail _ val)) conj cx

#print axioms finite_axis
#print axioms param_end
#print axioms param_finite
#print axioms star_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
