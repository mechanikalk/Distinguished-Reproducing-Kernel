import RHActBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Every pair in every frame obeys the same balance. Conversely,
    one pair with nonzero starting area determines the response.
    The final area can vanish in either test. -/
theorem act_sweep (s : rax_solution Q e K L) :
    ∀ x y p z, ((CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔
      ∀ e o f M D P u v i j a b, rw_marked Q e o f M D P →
      wa Q e f o u v a →
      ChartBack Q e o true x y u i → ChartBack Q e o true x y v j → wa Q e f o i j b →
      ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t) ∧
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔
      ∃ e o f M D P u v i j a b, rw_marked Q e o f M D P ∧ ¬ Origin Q a ∧
      wa Q e f o u v a ∧
      ChartBack Q e o true x y u i ∧ ChartBack Q e o true x y v j ∧ wa Q e f o i j b ∧
      ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t)) := by
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x y p z
  have all (h : CellAction Q (CalFirst (Contact.Agree Q)) x y p z) :
      ∀ e o f M D P u v i j a b, rw_marked Q e o f M D P →
      wa Q e f o u v a →
      ChartBack Q e o true x y u i → ChartBack Q e o true x y v j → wa Q e f o i j b →
      ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ v uv ui vj ij =>
      (act_area v ⟨uv,ui,vj,ij⟩).1 h
  have one (h : ∀ e o f M D P u v i j a b, rw_marked Q e o f M D P →
      wa Q e f o u v a →
      ChartBack Q e o true x y u i → ChartBack Q e o true x y v j → wa Q e f o i j b →
      ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t) :
      ∃ e o f M D P u v i j a b, rw_marked Q e o f M D P ∧ ¬ Origin Q a ∧
      wa Q e f o u v a ∧
      ChartBack Q e o true x y u i ∧ ChartBack Q e o true x y v j ∧ wa Q e f o i j b ∧
      ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t := by
    obtain ⟨i,ei⟩ := back_total w true x y e
    obtain ⟨j,fj⟩ := back_total w true x y f
    obtain ⟨b,ij⟩ := wa_total w i j
    exact ⟨e,o,f,M,D,P,e,f,i,j,e,b,w,fun q => am_one_live w ((am_is_zero w).mp q),
      wa_unit w,ei,fj,ij,h _ _ _ _ _ _ _ _ _ _ _ _ w (wa_unit w) ei fj ij⟩
  have back (h : ∃ e o f M D P u v i j a b, rw_marked Q e o f M D P ∧ ¬ Origin Q a ∧
      wa Q e f o u v a ∧
      ChartBack Q e o true x y u i ∧ ChartBack Q e o true x y v j ∧ wa Q e f o i j b ∧
      ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t) : CellAction Q (CalFirst (Contact.Agree Q)) x y p z := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v,na,uv,ui,vj,ij,eq⟩ := h
    exact (act_area v ⟨uv,ui,vj,ij⟩).2 na eq
  exact ⟨⟨all,fun h => back (one h)⟩,⟨fun h => one (all h),back⟩⟩

#print axioms act_sweep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
