import FramePencil

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

theorem negative_pencils (sym : ∀ {x y}, P x y → P y x)
    (cell : ∀ x y, P x y ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    Generation.Parallel P (fun x y => ∀ z, G y z= -G x z) := by
  have total (w : X) : ∃ v, ∀ y, G v y= -G w y := by
    obtain ⟨v,h0⟩ := row_multiples span w (-𝟙)
    exact ⟨v,fun y => by rw [h0,neg_mul,one_mul]⟩
  have col {x y : X} (h0 : ∀ z, G y z= -G x z) (k : X) : G k y= -G k x := by
    rw [←her y k,h0,cjN,her]
  refine ⟨total,?_,?_⟩
  · intro x
    obtain ⟨w,h0⟩ := total x
    exact ⟨w,fun y => by rw [h0,neg_neg]⟩
  intro k x y u v live xu yv
  have pass {a b : X} := Iff.intro
    (pencil_forward (x:=a) (y:=b) (k:=k) sym cell span)
    (pencil_backward sym cell her span live)
  refine pass.trans (Iff.trans ?_ pass.symm)
  rw [col xu,col yv]
  exact ⟨congrArg Neg.neg,neg_inj⟩

theorem negative_turn_rows (r : ReturnsAt K e f o)
    (cell : ∀ x y, Links K x y ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    Turn (Links K) (fun x y => ∀ z, G y z= -G x z) := by
  have par := negative_pencils (fun h => links_swap h) cell her span
  refine ⟨par,⟨o,r.spine.origin,?_⟩,?_,?_⟩
  · obtain ⟨w,neg⟩ := par.total o
    have same : w=o := by
      apply r.spine.pin
      intro y hit
      obtain ⟨v,rev⟩ := par.total y
      apply r.spine.origin v
      apply (cell _ _).mpr
      have value : G o v=G w y := by rw [neg,←her v o,rev,cjN,her]
      exact value.trans ((cell _ _).mp hit)
    exact same ▸ neg
  · intro x y z xy yz w
    apply (cell _ _).trans
    exact Iff.trans (by rw [yz,xy,neg_neg]) (cell z w).symm
  intro stay
  apply r.active
  intro y left
  obtain ⟨w,neg⟩ := par.total e
  have both := (cell _ _).mp ((stay _ _ neg y).mp left)
  rw [neg,(cell _ _).mp left,neg_neg] at both
  exact one_ne_neg_one both

/-- The first mark really has length one in the proposed pairing.
    This proof needs no normalization of the anchor or of the step. -/
theorem intrinsic_length_one (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    G e e=𝟙 := by
  have cells (x y) := (RayCycle.compact_link r (x:=x) (y:=y)).symm.trans (link x y)
  have neg := negative_turn_rows r cells her span
  obtain ⟨w,rev⟩ := neg.1.total e
  have edge := (pole_left r.spine (links_tests r.datum).1.geometry.anchor
    (show HalfTurn (Links K) e w from ⟨_,neg,rev⟩) e).mpr (r.spine.unit_pair (.inl rfl))
  have value := (cells _ _).mp edge
  rw [rev] at value
  exact neg_inj value

#print axioms negative_pencils
#print axioms negative_turn_rows
#print axioms intrinsic_length_one
end Concise.FieldModel.EventFrame
