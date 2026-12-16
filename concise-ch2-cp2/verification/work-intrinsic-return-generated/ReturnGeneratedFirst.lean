import ReturnGeneratedStages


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
open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel Concise.FieldModel.Ordered

/-- Each ordered stage is interpreted by its image on the real axis
    of the complexified union. The union supplies a square root for
    every nonnegative scalar, even before it exists at its own stage. -/
theorem ge_first_ordered (n : Nat) :
    ge_ordered (Concise.ClaudeModel.Q : Pt Euclid.Complex → Pt Euclid.Complex → Prop)
      pe pf po (fun a : series.At n => fun x =>
        x = (Cplx.ofReal (F:=Euclid.Line) (series.atStage n a), Fld.zero)) := by
  refine ⟨⟨fun a => ⟨_,rfl⟩,fun i j => i.trans j.symm,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro a _ rfl
    apply (model_adjoint_iff _ _).mpr
    exact pair_eq (Cplx.ext rfl neg_zero.symm) rfl
  · exact pair_eq (congrArg (Cplx.ofReal (F:=Euclid.Line)) (series.zero_at n)) rfl
  · exact pair_eq (congrArg (Cplx.ofReal (F:=Euclid.Line)) (series.one_at n)) rfl
  · rintro a b _ _ _ rfl rfl rfl
    apply (model_plus_iff _ _ _).mpr
    refine pair_eq ?_ rfl
    rw [← series.at_add]
    exact Cplx.ext rfl (add0 Fld.zero).symm
  · rintro a b _ _ _ rfl rfl rfl
    apply (model_times_iff _ _ _).mpr
    refine pair_eq ?_ rfl
    rw [← series.at_mul]
    let u : Euclid.Line := series.atStage n a
    let v : Euclid.Line := series.atStage n b
    change Cplx.ofReal (u * v) = Cplx.times (Cplx.ofReal u) (Cplx.ofReal v)
    apply Cplx.ext <;> dsimp only [Cplx.ofReal,Cplx.times] <;> fring
  rintro a _ rfl h
  obtain ⟨u,hu⟩ := (Euclid.square_iff (series.atStage n a)).mp ((sign_at n a).mpr h)
  refine (model_norm_iff _).mpr ⟨Cplx.ofReal u,?_⟩
  apply (Cplx.norm_eq _).trans
  apply congrArg (Cplx.ofReal (F:=Euclid.Line))
  change u*u + Fld.zero * Fld.zero = _
  rw [mul_zero,add0,hu]

/-- Every self-adjoint coordinate on this plane comes from a finite
    stage. The field induction is then realized by point operations. -/
theorem ge_first_generated (x : Pt Euclid.Complex)
    (h : Adjoint Concise.ClaudeModel.Q pe pf x x) :
    cb_constructible Concise.ClaudeModel.Q pe pf po x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (model_axis_iff x).mp h.radial
  have fixed := (model_adjoint_iff _ _).mp h
  have nb : b = -b := congrArg Cplx.im (congrArg Prod.fst fixed)
  have z : b+b = Fld.zero := (congrArg (fun t => b+t) nb).trans (addN b)
  have bz := (Cplx.sum_zero Euclid.stable b b (by rw [← mulD,z,mul_zero])).1
  subst b
  obtain ⟨n,t,ht⟩ := series.represent a
  apply ge_generated model_start n (ge_first_ordered n) (a:=t)
  exact pair_eq (Cplx.ext ht.symm rfl) rfl

/-- The omitted scalar appears as an internal equation on the plane. -/
theorem ge_first_gap :
    ¬ cb_cube (Concise.ClaudeModel.Q : Pt Euclid.Complex → Pt Euclid.Complex → Prop) pe pf := by
  rintro ⟨x,y,d,sq,cube,two⟩
  obtain ⟨a,rfl⟩ := (model_axis_iff x).mp (product_axes sq).1
  obtain rfl := (model_times_iff a a y).mp sq
  obtain rfl := (model_times_iff (a*a) a d).mp cube
  exact cb_complex (cb_series cb_rational) a (congrArg Prod.fst
    ((model_plus_iff Fld.one Fld.one _).mp two))

theorem ge_first :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X),
      rf_law Q e o ∧ Start Q e f o ∧
      (∀ x, Adjoint Q e f x x → cb_constructible Q e f o x) ∧ ¬ cb_cube Q e f :=
  ⟨Pt Euclid.Complex,Concise.ClaudeModel.Q,pe,pf,po,cb_field_law Euclid.stable Euclid.total,
    model_start,ge_first_generated,ge_first_gap⟩

#print axioms ge_first_ordered
#print axioms ge_first_generated
#print axioms ge_first_gap
#print axioms ge_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
