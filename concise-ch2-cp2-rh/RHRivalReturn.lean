import RHRivalConflict

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Double

variable {F : Type} [Fld F]
variable {x y z i j k l m n u v p q r s t : Vec F} {a b c d : F}

theorem rival_negate (x : Vec F) : scale (-𝟙) (scale (-𝟙) x) = x := by
  rw [scale_mul,show (-(𝟙 : F)) * (-𝟙) = 𝟙 by fring,scale_one]

theorem rival_opp : zero4 = add x z ↔ z = scale (-𝟙) x := by
  have eq : scale (𝟘 : F) x = zero4 := scale_zero _
  have e : scale (𝟙 : F) x = x := scale_one _
  have h := rival_diff (a:=(𝟘 : F)) (b:=𝟙) (p:=x) (z:=z)
  rw [eq,e,show (𝟘 : F) + -𝟙 = -𝟙 by fring] at h
  exact rival_sum.symm.trans h

theorem rival_side :
    let Q := Double.rel (F:=F)
    let C := ContactArea (ContactLevel Q)
    let A := fun x y => ∀ p q z, C x y p z ↔ C x y q z
    let B := fun x y => ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n
    (∀ x y, A x y ↔ h4 x y = -𝟙) ∧ (¬ ∃ i, A i i) ∧ Equivalent Q B := by
  intro Q C A B
  let J := scale (-(𝟙 : F))
  have back : ∀ x, J (J x) = x := rival_negate
  have val (x y : Vec F) : A x y ↔ h4 x y = -𝟙 :=
    rival_flat.trans ⟨fun h => neg_unique h,fun h => by rw [h,addN]⟩
  have sym : ∀ x y, A x y → A y x := by
    intro x y hit
    apply (val _ _).mpr
    rw [h4_swap,(val _ _).mp hit,cjN,cj1]
  have col (x y : Vec F) : A x y ↔ Q x (J y) := by
    apply (val _ _).trans
    change h4 x y = -𝟙 ↔ h4 x (scale (-𝟙) y) = 𝟙
    rw [h4_scale_right,cjN,cj1,neg_mul,one_mul]
    exact ⟨fun h => by rw [h,neg_neg],fun h => neg_inj (h.trans (neg_neg _).symm)⟩
  have blank (b : Vec F) : Origin A b ↔ b = zero4 :=
    (rival_origin_move back col b).trans Double.origin
  have opp (y n : Vec F) : IntrinsicSum A y n zero4 ↔ n = J y :=
    (rival_sum_move sym Double.symmetric back col y n zero4).trans
      (rival_sum.trans rival_opp)
  refine ⟨val,?_,?_⟩
  · rintro ⟨i,h⟩
    obtain ⟨a,ha⟩ := Fld.pyth i.1.1 i.1.2
    obtain ⟨b,hb⟩ := Fld.pyth i.2.1 i.2.2
    obtain ⟨c,hc⟩ := Fld.pyth a b
    change a * a† = ClaudeModel.h i.1 i.1 at ha
    change b * b† = ClaudeModel.h i.2 i.2 at hb
    change c * c† = a * a† + b * b† at hc
    have eq : c * c† = h4 i i := by rw [hc,ha,hb]; rfl
    exact Fld.one_ne_zero (Fld.aniso (𝟙 : F) c (by
      change (𝟙 : F) * 𝟙† + c * c† = 𝟘
      rw [cj1,mul1,eq]
      exact rival_flat.mp h)).1
  intro x y
  constructor
  · exact fun h => ⟨zero4,J y,(blank _).mpr rfl,(opp _ _).mpr rfl,
      (rival_swap back col _ _).mp h⟩
  rintro ⟨b,n,h,s,a⟩
  rw [(blank b).mp h] at s
  rw [(opp y n).mp s] at a
  exact (rival_swap back col _ _).mpr a

/-- The two readings share every answer. Both return, even
    though the answers disagree with one another at a unit. -/
theorem rival_return :
    let Q := Double.rel (F:=F)
    let C := ContactArea (ContactLevel Q)
    let A := fun x y => ∀ p q z, C x y p z ↔ C x y q z
    let B := fun x y => ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n
    let ret (T : Vec F → Vec F → Prop) (x y : Vec F) :=
      ((∃ i, T i i) ∧ B x y) ∨ ((¬ ∃ i, T i i) ∧ A x y)
    (¬ ∃ i, A i i) ∧ Equivalent Q B ∧ Equivalent Q (ret Q) ∧ Equivalent A (ret A) ∧
    (∀ x y p z, ContactArea (ContactLevel A) x y p z ↔ C x y p z) := by
  intro Q C A B ret
  obtain ⟨_,off,read⟩ := rival_side (F:=F)
  have yes : ∃ i, Q i i := ⟨e4,Double.loop⟩
  have level : Equivalent (ContactLevel A) Q := fun x y =>
    ⟨fun h => (read x y).mpr (h.resolve_left (fun s => off s.1)).2,
     fun h => .inr ⟨off,(read x y).mp h⟩⟩
  refine ⟨off,read,fun x y => (read x y).trans ?_,fun _ _ => ?_,?_⟩
  · exact ⟨fun h => .inl ⟨yes,h⟩,fun h => (h.resolve_right (fun s => s.1 yes)).2⟩
  · exact ⟨fun h => .inr ⟨off,h⟩,fun h => (h.resolve_left (fun s => off s.1)).2⟩
  intro x y p z
  exact (rival_area_same (Q:=Q) (R:=ContactLevel A) Double.symmetric
    (fun i j => (level i j).symm) x y p z).symm.trans
    (rival_area_same (Q:=Q) (R:=ContactLevel Q) Double.symmetric
    (fun i j => (rival_loop yes i j).symm) x y p z)

#print axioms rival_negate
#print axioms rival_opp
#print axioms rival_side
#print axioms rival_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
