import RHRivalModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

variable {F : Type} [Fld F] {f x y z p k : Pt F} {M D P : Pt F → Pt F → Prop}

/-- The scalar result fixes the point itself on the internal model. -/
theorem rival_cell (w : rw_marked ClaudeModel.Q pe po f M D P) :
    let Q := ClaudeModel.Q (F:=F)
    Concise.ContactInput.datum Q ∧ (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ z = sm (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) p) := by
  intro Q
  have pin : DistinctAxis Q pe := fun {_ _} _ h => row_inj h
  have d := op_prior.mp (rw_comparison.mpr ⟨pe,⟨po,f,M,D,P,w⟩,pin⟩)
  obtain ⟨_,_,_,_,_,_,_,interpret⟩ := rival_datum d
  obtain ⟨prod,sum⟩ := rival_model w
  have values := (interpret h prod sum).2
  have rule (x y p z : Pt F) (hit : ContactArea (ContactLevel Q) x y p z) :
      z = sm (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) p := by
    have eq (k : Pt F) : h z k = h (sm (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) p) k :=
      (values x y p z hit k).trans (h_sm_left _ _ _).symm
    exact pair_eq ((h_pe _).symm.trans ((eq pe).trans (h_pe _)))
      ((h_pf _).symm.trans ((eq pf).trans (h_pf _)))
  refine ⟨d,fun x y p z => ⟨rule _ _ _ _,fun eq => ?_⟩⟩
  obtain ⟨a,ans⟩ := (bare_formula w).1 x y p
  have act := (ans a).mpr am_refl
  have za := eq.trans (rule x y p a act).symm
  cases za
  exact act

theorem rival_silent (w : rw_marked ClaudeModel.Q pe po f M D P) :
    (∀ p z, ContactArea (ContactLevel ClaudeModel.Q) x y p z ↔ Origin ClaudeModel.Q z) ↔
      𝟙 + h x y = 𝟘 := by
  have rule := (rival_cell w).2 x y
  constructor
  · intro zero
    have silent := origin_iff'.mp ((zero pe _).mp ((rule pe _).mpr rfl))
    have eq : (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) * 𝟙 = 𝟘 := congrArg Prod.fst silent
    rw [mul1] at eq
    rcases Fld.dec (𝟙 + h x y) 𝟘 with z|n
    · exact z
    exact (ClaudeModel.mul_ne (ClaudeModel.mul_ne n n) n eq).elim
  intro eq p z
  apply (rule p z).trans
  rw [eq,zero_mul,zero_mul,show sm 𝟘 p = po from pair_eq (zero_mul _) (zero_mul _)]
  exact origin_iff'.symm

theorem rival_reverse (w : rw_marked ClaudeModel.Q pe po f M D P) :
    let Q := ClaudeModel.Q (F:=F)
    let C := ContactArea (ContactLevel Q)
    ∀ x y z, (∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z pe))) ↔
      (h x y = 𝟙 ∧ z = po) ∨ (h x y ≠ 𝟙 ∧ pe = sm (((𝟙 + -(h x y)) * (𝟙 + -(h x y))) * (𝟙 + -(h x y))) z) := by
  intro Q C x y z
  have step (n : Pt F) (s : IntrinsicSum Q x n po) :
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z pe)) ↔
      (h x y = 𝟙 ∧ z = po) ∨ (h x y ≠ 𝟙 ∧ pe = sm (((𝟙 + -(h x y)) * (𝟙 + -(h x y))) * (𝟙 + -(h x y))) z) := by
    have neg : h n y = -(h x y) :=
      neg_unique ((rival_model_sum w s y).symm.trans (h_po y))
    have silent : (∀ t r, C n y t r ↔ Origin Q r) ↔ h x y = 𝟙 := by
      apply (rival_silent w).trans
      rw [neg]
      exact ⟨fun e => neg_inj (neg_unique e),fun e => by rw [e,addN]⟩
    refine or_congr (and_congr silent origin_iff') (and_congr (not_congr silent) ?_)
    apply ((rival_cell w).2 n y z pe).trans
    rw [neg]
  constructor
  · rintro ⟨o,n,blank,s,a⟩
    rw [origin_iff'.mp blank] at s
    exact (step n s).mp a
  intro hit
  obtain ⟨n,s,_⟩ := (an_group w).inverse x
  exact ⟨po,n,ra_origin w,s,(step n s).mpr hit⟩

#print axioms rival_cell
#print axioms rival_silent
#print axioms rival_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
