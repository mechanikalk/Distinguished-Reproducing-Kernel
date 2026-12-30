import BLShift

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The readings which return to the initial weights after j passes. -/
def BLLayer (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (j : X)
    (G : X → X → Prop) : Prop :=
  BOData Q e o G ∧ G e e ∧
    ∃ H, BORepeat Q e o G j H ∧ BOAgree Q e o H (BLWeight Q e o F)

/-- Actual weights always give such a reading at the requested depth. -/
theorem bl_layer (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (path : BORepeat Q e o F j G) :
    BLLayer Q e o F j (BLWeight Q e o G) := by
  obtain ⟨hj,src⟩ := bo_layer w data path
  obtain ⟨I,back⟩ := bo_supply (F:=BLWeight Q e o G) hj
  exact ⟨bl_data w src,bl_weight_one w,I,back,bl_climb w data unit path back⟩

/-- Inverting the j scans cannot introduce a second choice of weights. -/
theorem bl_forced (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (path : BORepeat Q e o F j G) (layer : BLLayer Q e o F j H) :
    BOAgree Q e o H (BLWeight Q e o G) := by
  obtain ⟨coeff,_,R,left,lr⟩ := layer
  obtain ⟨other,_,S,right,rr⟩ := bl_layer w data unit path
  refine (bo_layers w coeff other left right am_refl).mp ?_
  intro n a b hn nn l r
  obtain ⟨c,hit⟩ := (bl_data w data).1 n hn nn
  exact am_trans (lr n a c hn nn l hit) (am_rev (rr n b c hn nn r hit))

theorem bl_layer_return (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (path : BORepeat Q e o F j G) (layer : BLLayer Q e o F j H) :
    BLReturn Q e o G H := by
  have src := (bo_layer w data path).2
  have same := bl_forced w data unit path layer
  have ret := bl_reproduce w src (bk_unit w unit path)
  intro n t hn nn scan
  have col := bl_cols w src (bl_data w src) hn nn
  obtain ⟨u,read⟩ := bo_exists w col (rc_null am_refl) hn
  refine am_trans (bo_forward w col ?_ scan read) (ret n u hn nn read)
  intro m a b hm nm l r
  exact bl_match w src hm nm hn nn am_refl am_refl (fun _ _ => same m _ _ hm nm) l r

#print axioms BLLayer
#print axioms bl_layer
#print axioms bl_forced
#print axioms bl_layer_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
