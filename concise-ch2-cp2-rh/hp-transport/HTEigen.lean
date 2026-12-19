import HTSelf

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- Eigen-equation tested by whole columns. No location of h is imposed. -/
def HTEigen (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (h : X)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HTAction Q e o F R U V ∧ (∃ m, HTPair Q e o F U U m ∧ ¬ SameRow Q m o) ∧
    ∀ W, HTValid Q e W → ∀ a b,
      HTPair Q e o F U W a → HTPair Q e o F V W b → am_mul Q e o h a b

/-- Reality from matching the two transports, without a centering
    parameter or a prescribed sign. -/
theorem ht_real (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HTEigen Q e o F R h U V) : am_star Q e o h h := by
  obtain ⟨ru,rv,all⟩ := ht_symmetric w idx ev.1
  obtain ⟨m,uu,live⟩ := ev.2.1
  obtain ⟨a,vu⟩ := ht_pair_total w idx rv ru
  obtain ⟨b,uv⟩ := ht_pair_total w idx ru rv
  have same := all U V ev.1 a b vu uv
  have real := am_star_move w (ht_pair_star w idx vu uv) am_refl (am_rev same)
  exact graph_real_factor w (ht_pair_star w idx uu uu) live (ev.2.2 U ru m a uu vu) real

theorem ht_pair_axis (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (pair : HTPair Q e o F U W m) : Aligned Q e m := by
  obtain ⟨a,b,left,right,plus⟩ := pair
  exact an_sum_axis w (ht_read_axis w idx left) (ht_read_axis w idx right) plus

/-- Distinct values force orthogonality, even when the squares agree. -/
theorem ht_orthogonal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (left : HTEigen Q e o F R h U V) (right : HTEigen Q e o F R g W Y)
    (diff : ¬ SameRow Q h g) (overlap : HTPair Q e o F U W m) : SameRow Q m o := by
  obtain ⟨ru,rv,all⟩ := ht_symmetric w idx left.1
  obtain ⟨rw,ry,_⟩ := ht_symmetric w idx right.1
  obtain ⟨n,wu⟩ := ht_pair_total w idx rw ru
  obtain ⟨a,vw⟩ := ht_pair_total w idx rv rw
  obtain ⟨b,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨c,yu⟩ := ht_pair_total w idx ry ru
  have ma := left.2.2 W rw m a overlap vw
  have nc := right.2.2 U ru n c wu yu
  have ng := ht_pair_star w idx wu overlap
  have real := ht_real w idx right
  obtain ⟨t,mt,_⟩ := am_total w (am_star_axis w real) m
  have bt := am_star_congr w (ht_pair_star w idx yu uy)
    (ac_star_product w real ng nc mt) am_refl
  have rm := ht_pair_axis w idx overlap
  rcases ro_cases w m with blank|live
  · exact blank
  exact (diff ((am_cancel w live (aq_comm w ma rm) (aq_comm w mt rm)).mpr
    (am_trans (all W Y right.1 a b vw uy) bt))).elim

#print axioms HTEigen
#print axioms ht_real
#print axioms ht_pair_axis
#print axioms ht_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
