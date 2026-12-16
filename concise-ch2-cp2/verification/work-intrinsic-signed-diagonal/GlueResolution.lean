import GlueOrbit
import GlueMoment

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

/-- Work at the resolution originally supplied by X itself. The
    temperature and its representation are allowed to change. -/
theorem visible_cone
    (seen : History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint X X) Y) :
    Cone ((compactPoint X X).1 + -(compactPoint Y Y).1) := by
  obtain ⟨law,eq⟩ := ReflectionExamples.model_frame F
  have d := model_tests F
  have key : Entries (compactPoint (F:=F)) Y Y (compactPoint Y Y) := rfl
  obtain ⟨_,⟨v,u,adj,prod⟩,sum⟩ := (History.visible_iff law key).mp seen
  have va := (gap_adjoint d eq _ _).mpr adj
  obtain ⟨b,rfl⟩ := (model_axis_iff v).mp va.radial
  obtain rfl := (model_adjoint_iff b u).mp va
  obtain rfl := (model_times_iff b b† _).mp ((gap_times d eq _ _ _).mpr prod)
  have add := (model_plus_iff (compactPoint Y Y).1 (b*b†) _).mp ((gap_plus d eq _ _ _).mpr sum)
  have e : (compactPoint X X).1=(compactPoint Y Y).1 + b*b† := congrArg Prod.fst add
  rw [e]
  exact ⟨b,by fring⟩

theorem reflect_cube (ha : Cone a) (hb : Cone b) (na : a≠𝟘)
    (upper : Cone (cu a + -cu b)) : Cone (a + -b) := by
  have sum := cone_join (cone_prod ha hb) (cone_prod hb hb)
  apply cone_divide (cone_join (cone_prod ha ha) sum)
    (cone_strict (cone_prod ha ha) sum (mul_ne na na))
  rw [show (a*a+(a*b+b*b))*(a + -b) = cu a + -cu b by fring [cu]]
  exact upper

theorem visible_scale (nx : X≠po)
    (seen : History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint X X) (sm a X)) :
    Cone (𝟙 + -(a†*a)) := by
  have hx : Cone (h X X) := norm_witness X
  have hu : Cone (h (sm a X) (sm a X)) := norm_witness (sm a X)
  have k := reflect_cube (cone_join cone_one hx) (cone_join cone_one hu)
    (read_diag_positive X) (visible_cone seen)
  rw [h_sm_left,h_sm_right] at k
  apply cone_divide hx (norm_ne nx)
  rw [show h X X*(𝟙 + -(a†*a)) = 𝟙+h X X + -(𝟙+a*(a†*h X X)) by fring]
  exact k

theorem visible_twins (nx : X≠po) (cross : a†*b=𝟙)
    (left : History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint X X) (sm a X))
    (right : History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint X X) (sm b X)) :
    a=b := by
  obtain ⟨h₁,h₂,rs⟩ := crossed_norms cross
  obtain ⟨gap,read⟩ := twin_gap h₁ h₂ rs
  exact (crossed_unit cross).mp (read.mp (cone_complement gap
    (cone_join (visible_scale nx left) (visible_scale nx right)) (by fring [two])))

/-- One old resolution, at one live input, is sufficient. Nothing
    requires the witnesses in its successor fibre to be identical. -/
theorem one_resolution (step : ∀ X U, M X U → Update compactPoint negPoint po M X U)
    (nz : Z≠po)
    (seen : ∀ W, M Z W →
      History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint Z Z) W)
    (cell : M X U) :
    ∃ a : F, a*a = -𝟙 ∧ a† = -a ∧ U=sm a X ∧
      CycleForms.Compatible (sm a) ∧ (∀ Y, Y ≠ po → M Y (sm a Y)) := by
  obtain ⟨a,b,_,_,sa,_,ab,e,all⟩ := orbit_pair step cell
  have cross : a†*b=𝟙 := by rw [sa,neg_mul,ab,neg_neg]
  have eq := visible_twins nz cross (seen _ (all Z nz).1) (seen _ (all Z nz).2)
  have sq := (paired_equal ab).mpr eq
  exact ⟨a,sq,sa,e,(exact_iff _).mpr ⟨a,sq,sa,fun _ => rfl⟩,fun _ ny => (all _ ny).1⟩

#print axioms visible_cone
#print axioms reflect_cube
#print axioms visible_scale
#print axioms visible_twins
#print axioms one_resolution
end Concise.FieldModel.SectionGlue
