import NativePolarTransportOperationsFinite

/-! The preceding mark is unique by translation cancellation. The
exclusion of returns now gives the recursion equations and unique
outputs for every total deterministic transition, including area powers. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Generation AreaLaw
open NativeIncidencePlane (Radial)
open Projective (Mark RecGraph RecEquations TotalStep)
universe u
variable {X : Type} {Q : X → X → Prop} {e f o x y : X}
variable {Y : Sort u} {init : Y} {step : X → Y → Y → Prop} {allowed : Y → Prop}
variable (p : Spine Q e f o) (a : Anchor Q e)
include p a

theorem direct_rec_equations : RecEquations Q e init step (RecGraph Q e init step) := by
  refine ⟨fun _ _ g => g.mark,fun _ ho _ => rec_zero (no_return p a) ho,?_⟩
  intro j k mj s b
  refine ⟨fun g => ?_,fun ⟨_,v,u⟩ => v.next s u⟩
  rcases rec_cases g with zero|⟨_,_,v,t,w⟩
  · exact (no_return p a mj s zero.1).elim
  · have m := Seed.moves p.incidence p.moves
    have add := p.incidence.projective_plus p.moves
    obtain rfl := m.cancel p.origin (m.commute p.origin ((add _ _ _).mp t))
      (m.commute p.origin ((add _ _ _).mp s))
    exact ⟨_,v,w⟩

theorem direct_rec_value (start : allowed init) (move : TotalStep Q e allowed step)
    (mx : Mark Q e x) : ∃ b, allowed b ∧ RecGraph Q e init step x b ∧
      ∀ c, RecGraph Q e init step x c → c=b := by
  have sol := direct_rec_equations (init:=init) (step:=step) p a
  refine mx.induction (fun t => ∃ b, allowed b ∧ RecGraph Q e init step t b ∧
    ∀ c, RecGraph Q e init step t c → c=b) ?_ ?_
  · exact fun _ ho => ⟨_,start,.zero ho,fun _ => (sol.zero _ ho _).mp⟩
  · rintro j k mj ⟨b,ok,g,unique⟩ s
    obtain ⟨_,hc,w,one⟩ := move j mj b ok
    refine ⟨_,hc,g.next s w,fun d h => ?_⟩
    obtain ⟨_,v,t⟩ := (sol.succ _ _ mj s d).mp h
    exact one d (unique _ v ▸ t)

theorem direct_area_power_value (rx : Radial Q e x) (my : Mark Q e y) :
    AxisValue Q e (AreaPower Q e f x y) := by
  have mul := p.incidence.projective_times p.moves
  have move : TotalStep Q e (Radial Q e) (fun _ b c => Projective.times Q e b x c) := by
    intro _ _ b rb
    obtain ⟨_,t⟩ := p.product rb rx
    exact ⟨_,PencilMoves.product_axis t,(mul _ _ _).mpr t,
      fun _ h => p.incidence.rays.single ((mul _ _ _).mp h) t⟩
  obtain ⟨z,rz,g,unique⟩ := direct_rec_value p a (init:=e) (.inl rfl) move my
  exact ⟨z,rz,(area_power_iff p a _ _ _).mpr ⟨rx,g⟩,
    fun _ w => unique _ ((area_power_iff p a _ _ _).mp w).2⟩

#print axioms direct_rec_equations
#print axioms direct_rec_value
#print axioms direct_area_power_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
