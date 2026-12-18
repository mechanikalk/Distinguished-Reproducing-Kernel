import RHBasisProductEval
import RHBasisOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Any witnessed evaluation takes its value on the recovered axis. -/
theorem basis_eval_axis (w : rw_marked Q e o f M D P) (s : IndexSum Q o I H)
    (ev : BasisEval Q e o H A x y) : Aligned Q e y := by
  unfold BasisEval at ev
  refine index_axis w s ?_ ev
  rintro _ _ _ ⟨_,_,_,power,mul⟩
  exact am_closed w mul (rpow_axis w power)

theorem basis_eval_total (w : rw_marked Q e o f M D P) (s : IndexSum Q o I H)
    (idx : ∀ j, I j → rc_count Q e o j) (vec : BasisVector Q e o I A) (rx : Aligned Q e x) :
    ∃ y, BasisEval Q e o H A x y := by
  unfold BasisEval
  refine index_total w s ?_
  intro j hj
  obtain ⟨a,ja⟩ := (vec j hj).1
  obtain ⟨p,_,power,_⟩ := rpow_total w rx (idx j hj)
  obtain ⟨z,ap,_⟩ := am_total w (zr_axis w ((vec j hj).2.1 _ ja)) p
  exact ⟨z,a,p,ja,power,ap⟩

theorem basis_eval_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (s : IndexSum Q o I H) (idx : ∀ j, I j → rc_count Q e o j)
    (vec : BasisVector Q e o I A) (rx : Aligned Q e x)
    (ev : BasisEval Q e o H A x y) (alt : BasisEval Q e o H A x z) : y = z := by
  apply pin (rw_exact pin (basis_eval_axis w s alt))
  unfold BasisEval at ev alt
  refine index_single w s ?_ ev alt
  rintro j _ _ hj ⟨a,p,ja,jp,ap⟩ ⟨b,q,jb,jq,bq⟩
  have eq := (vec j hj).2.2 _ _ ja jb
  subst b
  obtain ⟨_,_,_,one⟩ := rpow_total w rx (idx j hj)
  exact am_congr w ap bq am_refl (am_trans (one p jp) (am_rev (one q jq)))

#print axioms basis_eval_axis
#print axioms basis_eval_total
#print axioms basis_eval_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
