import ReturnBareSkew

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- Every half-path to the opposite has the same geometric meaning.
    It is a simultaneous symmetry and its square is intrinsic negation. -/
theorem ls_half_turn (w : ls_marked Q e o f M D)
    (neg : mg_opposite Q e a) (h : pmv_pair Q H J)
    (ei : H e i) (ia : H i a) :
    pmv_pair Q H H ∧
    (∀ {x y z}, H x y → J x z → SameRow Q y z) ∧
    (∀ {x y z}, H x y → H y z → mg_opposite Q x z) ∧
    ∃ j, i≠j ∧ H a j ∧ H j e ∧ J j e ∧
      ls_star Q e o i j ∧ ls_inverse Q e i j ∧ mg_opposite Q i j := by
  have base := ls_base w
  have fr := (ls_frame.mp ⟨f,D,w⟩).1
  have eq := mg_negative (ls_input.mp ⟨e,o,M,f,D,w⟩) fr
  have pn := cf_opposite (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have m := (cpx_pairs base).1 _ _ h
  obtain ⟨j,je⟩ := h.2.1.2.1 e
  obtain ⟨ne,s,ij,mul⟩ := ls_skew w neg h ei ia je
  have rj := (ls_image base (rb_shift_back (sc_swap w.1 m)) (b:=j) je).1
  have ri := (ls_image base m ei).1
  have he := (ls_action w h ei rj).mpr ((ls_mul_iff w ri rj).mp mul)
  obtain ⟨agree,both⟩ := ls_diagonal base h he je
  have square {x y z} (xy : H x y) (yz : H y z) : mg_opposite Q x z := by
    obtain ⟨b,xb⟩ := pn.1.1.1 x
    have bz := ls_faithful base pn.1 (sc_double m) ((eq _ _).mp neg) ⟨i,ei,ia⟩
      (fun _ => Iff.rfl) xb ⟨y,xy,yz⟩
    exact (eq _ _).mpr ((ir_carry_sum (dc_rows w.1) 
      (show SameRow Q x x from fun _ => Iff.rfl) bz (show SameRow Q o o from fun _ => Iff.rfl)).mp xb)
  obtain ⟨t,at'⟩ := h.1.1 a
  have same := sc_row pn.1 ((eq _ _).mp ij) ((eq _ _).mp (square ia at'))
  have aj := ent_row_pin base rj same
  exact ⟨both,@agree,fun xy yz => square xy yz,j,ne,aj ▸ at',he,je,s,
    ⟨H,J,h,ei,he⟩,ij⟩

#print axioms ls_half_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
