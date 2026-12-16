import FrameChart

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

theorem unit_representation (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (x : X) :
    ContactUnit (Links K) x ↔ G x x=𝟙 := by
  have cells (x y) := (RayCycle.compact_link r (x:=x) (y:=y)).symm.trans (link x y)
  have neg := negative_turn_rows r cells her span
  obtain ⟨w,rev⟩ := neg.1.total x
  have edge := pole_left r.spine (links_tests r.datum).1.geometry.anchor
    (show HalfTurn (Links K) x w from ⟨_,neg,rev⟩) x
  refine (pole_pair r.spine (links_tests r.datum).1.geometry.anchor x).trans
    (edge.symm.trans ((cells _ _).trans ?_))
  rw [rev]
  exact ⟨neg_inj,congrArg Neg.neg⟩

theorem marked_gram (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    G e e=𝟙 ∧ G f f=𝟙 ∧ G e f=𝟘 ∧ G f e=𝟘 ∧ (∀ a, G a o=𝟘) := by
  have cells (x y) := (RayCycle.compact_link r (x:=x) (y:=y)).symm.trans (link x y)
  have unit := intrinsic_length_one r link her span
  have atUnit := unit_representation r link her span
  obtain ⟨_,d,ef,_,_⟩ := r.spine.exchange
  have second := (atUnit f).mp (project_contact (fun h => links_swap h) d ef
    ((atUnit e).mpr unit))
  have zero (a : X) : G a o=𝟘 := by
    rcases Fld.dec (G a o) 𝟘 with eq|nz
    · exact eq
    obtain ⟨t,h0⟩ := row_target nz (-𝟙)
    obtain ⟨w,p⟩ := row_multiples span a t
    exact (r.spine.origin w (links_swap ((cells w o).mpr ((p o).trans h0)))).elim
  have orth := (pencil_forward (fun h => links_swap h) cells span r.spine.high).symm.trans (zero e)
  exact ⟨unit,second,orth,by rw [←her e f,orth,cj0],zero⟩

theorem mark_expansion (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (x y : X) :
    G x y=G x e*G e y + G x f*G f y := by
  obtain ⟨ee,ff,ef,fe,_⟩ := marked_gram r link her span
  obtain ⟨s,row⟩ := span e f (G x e) (G x f)
  have first : G e x=G e s := by rw [←her x e,←her s e,row,ee,fe,mul_zero,add0,mul1]
  have second : G f x=G f s := by rw [←her x f,←her s f,row,ef,ff,mul_zero,zero_add,mul1]
  have cells (x y) := (RayCycle.compact_link r (x:=x) (y:=y)).symm.trans (link x y)
  have same := r.joint x s (pencil_backward (fun h => links_swap h) cells her span r.active first)
    (pencil_backward (fun h => links_swap h) cells her span r.spine.upright second)
  exact ((Fld.dec (G x y) (G s y)).resolve_right
    (fun ne => r.thin same (fun eq => ne (congrArg (fun w => G w y) eq)))).trans (row y)

#print axioms unit_representation
#print axioms marked_gram
#print axioms mark_expansion
end Concise.FieldModel.EventFrame
