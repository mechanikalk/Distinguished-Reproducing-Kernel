import OrderLost

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Mesh
variable {F : Type} [Fld F]
open Concise.FieldModel.Escape (den_pos leftEnd)
open Flow

/- A rational run in the real alphabet keeps its prescribed samples.
   This lets the diagonal test exclude a proposed centre at *each*
   sufficiently late cutoff, even for the double-negated ball test. -/
theorem printed_cut (fix : ∀ x : F, x†=x) (dec : ∀ x : F, Decidable (Square x))
    (l : Listing F) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
    ∃ U, Printed P pe pe U ∧ FastGraph P pe U ∧ RealAxis.Compatible P pe U ∧
      (∀ j, Mark P pe j → ∃ z, RealAxis.Through P pe U j z ∧ U j z) ∧
      ∀ z, ∃ N : Nat, ∀ m : Nat, N ≤ m →
        ¬ RealAxis.Through P pe U (Cplx.ofReal (count F m),𝟘) z := by
  letI := Cplx.field fix
  intro P eq
  let pick := chooseDigit dec l.decode
  obtain ⟨U,⟨i,gi,pr,speed,_⟩,samples⟩ := rational_run fix eq (leftEnd pick) Escape.den den_pos
    (sample F pick) (sample_num fix pick) (sample_speed fix pick (digit_cap dec l.decode))
  have d := model_tests (Cplx F)
  have dp := move_tests d eq
  have h := dp.1.geometry
  have ab : Abelian P pe pf := dilation_order h.spine h.anchor dp.2
  have g : RowGraph P pe pf po (RowQuadrance P pe pf po) := .inl fun _ _ _ => Iff.rfl
  have print := ContactsTest.printed_real h ab g gi pr
  have fast := ContactsTest.projected_fast h ab g gi pr speed
  have adj (x : F) : Adjoint P pe pf (Cplx.ofReal x,𝟘) (Cplx.ofReal x,𝟘) :=
    (gap_adjoint d eq _ _).mp
      ((model_adjoint_iff (Cplx.ofReal x) _).mpr (pair_eq (Cplx.ext rfl neg_zero.symm) rfl))
  have mob := twin_mobile dp (gap_twin d eq (model_twin (Cplx F)))
  have turn := (generator_iff mob).mp gi
  have mo := on_turn mob turn
  have basic : Basis.Basic P pe pf i :=
    ⟨turn.panel,Polar.no_return h.spine h.anchor,turn.turn⟩
  refine ⟨_,print,fast,RealAxis.speed_compatible basic mo print fast,?_,?_⟩
  · intro j mj
    obtain ⟨z,rz,uz,_,good⟩ := RealAxis.prefix_centre basic h.spine mo print fast mj
    exact ⟨z,⟨rz,good⟩,uz⟩
  intro z
  let n := l.encode z.1.re
  let b := Escape.den (n+1)
  refine ⟨4*(b*b)+(n+1),?_⟩
  intro m bound through
  have late : n+1 ≤ m := Nat.le_trans (Nat.le_add_left _ _) bound
  have big : 4*(b*b) < m+1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) bound)
  have mn := mark_count fix eq m
  obtain ⟨a,ra,_⟩ := radius_exists mob mn
  let x : Pt (Cplx F) := (Cplx.ofReal (sample F pick m),𝟘)
  apply through.2 _ _ mn mn x z a a
    (.inl ⟨_,samples m,(Readings.reading_self_iff h g).mpr (adj _)⟩)
    (.inr ⟨rfl,now mob mn⟩) ra ra
  rintro ⟨w,hx,hz⟩
  let W := fun j y => j = ((Cplx.ofReal (count F m),𝟘) : Pt (Cplx F)) ∧ y = x
  have hit : Intersects P pe W z := by
    rintro j mj y ⟨rfl,rfl⟩
    exact ⟨a,w,ra,hx,ball_reverse mob (radius_positive mob mj ra) hz⟩
  obtain ⟨t,gap⟩ := meeting_square fix eq hit m _ ⟨rfl,rfl⟩
  have listed : z.1.re = l.decode n := (l.back _).symm
  rw [addA,listed] at gap
  exact avoid fix dec l.decode n late big (sq_add fix sq_prod sq_prod) gap

#print axioms printed_cut
end Mesh
end Concise.FieldModel
