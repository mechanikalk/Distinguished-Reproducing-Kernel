import BOIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- Test every positive integral magnification against the square of
    the index, eventually, on the double running totals. -/
def BOThin (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧
      ∀ x u y z, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x →
        BOTotal Q e o G x u → am_mul Q e o m u y → am_mul Q e o x x z → Box Q e o y z

/-- The order is at least k if the k-th reading is small at this scale. -/
def BOFades (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (k : X) : Prop :=
  ∃ G, BORepeat Q e o F k G ∧ BOThin Q e o G

theorem bo_box (w : rw_marked Q e o f M D P) (same : SameRow Q u v)
    (box : Box Q e o u n) : Box Q e o v n := by
  obtain ⟨a,ha,bound,eq|neg⟩ := box
  · exact ⟨a,ha,bound,.inl (am_trans (am_rev same) eq)⟩
  exact ⟨a,ha,bound,.inr ((ag_rows w am_refl same am_refl).mp neg)⟩

theorem bo_thin (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (eq : BOAgree Q e o (BOTotal Q e o F) (BOTotal Q e o G))
    (thin : BOThin Q e o F) : BOThin Q e o G := by
  intro m hm nm
  obtain ⟨b,hb,all⟩ := thin m hm nm
  refine ⟨b,hb,?_⟩
  intro x u y z hx nx bx obs mu xx
  obtain ⟨v,old⟩ := (bo_sum_data w (bo_sum_data w src)).1 x hx nx
  obtain ⟨r,mv,_⟩ := am_total w (cd_axis w hm) v
  exact bo_box w (am_congr w mv mu am_refl (eq x v u hx nx old obs))
    (all x v r z hx nx bx old mv xx)

/-- A complete reading at that depth can be used in place of
    the existential one, even under a new presentation of the input. -/
theorem bo_replace (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (out : BOData Q e o H) (same : BOAgree Q e o F H)
    (right : BORepeat Q e o H j I) (kj : SameRow Q k j) :
    BOFades Q e o F k ↔ BOThin Q e o I := by
  have hI := bo_layer w out right
  have step : ∀ G, BORepeat Q e o F k G → BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o I) :=
    fun _ left => (bo_total_iff w (bo_layer w src left).2 hI.2).mpr
      ((bo_layers w src out left right kj).mpr same)
  constructor
  · rintro ⟨G,left,thin⟩
    exact bo_thin w (bo_layer w src left).2 (step G left) thin
  intro thin
  obtain ⟨G,left⟩ := bo_supply (F:=F) (count_move w hI.1 (am_rev kj))
  exact ⟨G,left,bo_thin w hI.2 (fun x v u hx nx l r =>
    am_rev (step G left x u v hx nx r l)) thin⟩

#print axioms BOThin
#print axioms BOFades
#print axioms bo_box
#print axioms bo_thin
#print axioms bo_replace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
