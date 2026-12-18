import RHRivalSplit
import RHRivalUniform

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

theorem rival_model_sum (w : rw_marked ClaudeModel.Q pe po f M D P)
    (s : IntrinsicSum ClaudeModel.Q x y z) (k : Pt F) : h z k = h x k + h y k := by
  have a : IntrinsicSum ClaudeModel.Q x y (ad x y) := by
    refine ⟨fun i j t => t = ad i j,⟨fun _ _ => ⟨_,rfl⟩,?_,?_⟩,rfl⟩
    · intro o blank t
      rw [origin_iff'.mp blank]
      change t = ad po t ∧ t = ad t po
      constructor <;> apply pair_eq <;> fring [ad,po]
    intro i a b c d m n live ab cd ac bd
    have ni := not_origin.mp live
    cases ac
    cases bd
    apply (same_iff' ni).mpr
    rw [h_ad_left,h_ad_left,(same_iff' ni).mp ab,(same_iff' ni).mp cd]
  rw [row_inj ((an_group w).single s a),h_ad_left]

/-- On the negative contact presentation, the product reads the
    negative of the pairing. Its zero case uses the blank row. -/
theorem rival_model_product (a : ContactProduct ClaudeModel.Q x y p z) :
    z = sm (-(h x y)) p := by
  apply row_inj
  intro t
  apply (a t).trans
  constructor
  · rintro ⟨_,_,u,v,pair,ux,pv,uy,vt⟩
    obtain ⟨c,act⟩ := hs_model_scalar (repeat_paired.mp pair)
    have eq : -(h x y) = c := by
      rw [act _ _ ux,h_sm_left,show h u y = -𝟙 from uy,mul_neg,mul1,neg_neg]
    rw [eq,← act _ _ pv]
    exact vt
  intro hit
  have nz : -(h x y) ≠ 𝟘 := by
    intro eq
    rw [eq,show sm 𝟘 p = po from pair_eq (zero_mul _) (zero_mul _)] at hit
    exact not_Q_po t hit
  let c := -(h x y)
  refine ⟨_,_,sm (Fld.inv c) x,sm c p,repeat_paired.mpr (hs_model_scale_pair nz),?_,rfl,?_,hit⟩
  · change x = sm c (sm (Fld.inv c) x)
    apply pair_eq
    · change x.1 = c * (Fld.inv c * x.1)
      rw [← mulA,mulI nz,one_mul]
    change x.2 = c * (Fld.inv c * x.2)
    rw [← mulA,mulI nz,one_mul]
  change h (sm (Fld.inv c) x) y = -𝟙
  have eq : h x y = -c := (neg_neg _).symm
  rw [h_sm_left,eq,mul_neg,mulC,mulI nz]

/-- The two interpretation laws hold together in the constructed
    model, with the actual normalized pairing as the reading. -/
theorem rival_model (w : rw_marked ClaudeModel.Q pe po f M D P) :
    let R := ContactLevel (ClaudeModel.Q (F:=F))
    (∀ x y p z, ContactProduct R x y p z → ∀ k, h z k = h x y * h p k) ∧
    (∀ x y z, IntrinsicSum R x y z → ∀ k, h z k = h x k + h y k) := by
  intro R
  let J := sm (-(𝟙 : F))
  have back (x : Pt F) : J (J x) = x :=
    pair_eq (by unfold J; fring [sm]) (by unfold J; fring [sm])
  have col (x y : Pt F) : R x y ↔ ClaudeModel.Q x (J y) := by
    have a := rival_split_level w x (y.1†,y.2†)
    rw [show ((y.1†)†,(y.2†)†) = y from pair_eq (cjJ _) (cjJ _)] at a
    apply a.symm.trans
    apply (rival_loop ⟨pe,Split.loop⟩ x _).trans
    apply Split.column.trans
    have eq : Split.reflection (y.1†,y.2†) = J y :=
      pair_eq (by fring [Split.reflection,sm]) (by fring [Split.reflection,sm])
    rw [eq]
  obtain ⟨⟨_,v⟩,_⟩ := bare_transfer w (bare_level w).2
  refine ⟨?_,fun x y z s => rival_model_sum w ((rival_sum_move v.1 w.1 back col x y z).mp s)⟩
  intro x y p z prod k
  have eq := rival_model_product (rival_product_move v.1 w.1 back col prod)
  change z = sm (-(h x (sm (-𝟙) y))) p at eq
  rw [eq,h_sm_left,h_sm_right]
  fring

#print axioms rival_model_sum
#print axioms rival_model_product
#print axioms rival_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
