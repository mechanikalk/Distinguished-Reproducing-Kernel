import NativeFactorsFixed

/-! From arbitrary input, any occupied second pass certifies that the first pass was already a solution. Further passes give the same result even without a decision procedure for occupancy. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem second_solution (l : LiveReading (Stabilized K)) :
    ∃ e f o, Datum (Regrow K) e f o := by
  obtain ⟨e,_,o,h⟩ := regrow_live.mp l
  obtain ⟨i,t⟩ := on_regrow h.live h.1
  exact ⟨e,i,o,t⟩

theorem second_live : LiveReading (Stabilized K) ↔
    LiveReading (Regrow K) ∧ Agree (Regrow K) (Stabilized K) :=
  ⟨fun h => regrow_solution.mpr (second_solution h),
    fun ⟨⟨_,_,_,a⟩,b⟩ => ⟨_,_,_,(b _ _ _).mp a⟩⟩

theorem regrow_sub : Subtable (Stabilized K) (Regrow K) :=
  fun x y z k => ((second_live.mp ⟨x,y,z,k⟩).2 x y z).mpr k

theorem stable_model (h : LiveReading (Stabilized K)) :
    ∃ e f o, Datum (Stabilized K) e f o := by
  obtain ⟨_,_,_,d⟩ := second_solution h
  have r := Reconstructs.replace (self_consistent.mpr d)
    (fun x y z => ((second_live.mp h).2 x y z).symm)
  exact ⟨_,_,_,self_consistent.mp (r.under r.both.1)⟩

theorem regrow_stable (K : X → X → X → Prop) :
    Agree (Stabilized K) (Regrow (Stabilized K)) :=
  fun x y z => ⟨fun k => ((regrow_solution.mpr
    (stable_model ⟨x,y,z,k⟩)).2 x y z).mp k,regrow_sub x y z⟩

theorem regrow_twice (h : Agree K (Regrow K)) : Agree K (Stabilized K) := by
  intro x y z
  refine ⟨?_,fun k => (h x y z).mpr (regrow_sub _ _ _ k)⟩
  intro k
  obtain ⟨_,_,_,d⟩ := regrow_solution.mp ⟨⟨_,_,_,k⟩,h⟩
  have r := Reconstructs.replace (self_consistent.mpr d) (fun x y z => (h x y z).symm)
  exact (r.regrow x y z).mp ((h x y z).mp k)

theorem stabilized_idempotent (K : X → X → X → Prop) :
    Agree (Stabilized K) (Stabilized (Stabilized K)) :=
  regrow_twice (regrow_stable K)

theorem stable_solution : LiveReading K ∧ Agree K (Stabilized K) ↔
    ∃ e f o, Datum K e f o := by
  constructor
  · rintro ⟨⟨x,y,z,k⟩,v⟩
    obtain ⟨_,_,_,d⟩ := stable_model ⟨_,_,_,(v x y z).mp k⟩
    have r := Reconstructs.replace (self_consistent.mpr d) v
    exact ⟨_,_,_,self_consistent.mp (r.under r.both.1)⟩
  intro h
  obtain ⟨l,t⟩ := regrow_solution.mpr h
  exact ⟨l,regrow_twice t⟩

#print axioms second_solution
#print axioms second_live
#print axioms regrow_sub
#print axioms stable_model
#print axioms regrow_stable
#print axioms regrow_twice
#print axioms stabilized_idempotent
#print axioms stable_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
