import RHRivalFaces
import RHRivalReturn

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

open Double

/-- Simultaneous exact return of the two readings, point recognition
    and a four-cycle can coexist with two distinct output rows. -/
theorem rival_four :
    let Q := Double.rel (F:=Complex)
    let e := e4 (F:=Complex)
    let C := ContactArea (ContactLevel Q)
    let A (T : Vec Complex → Vec Complex → Prop) (x y : Vec Complex) :=
      ∀ p q z, ContactArea (ContactLevel T) x y p z ↔ ContactArea (ContactLevel T) x y q z
    let B (T : Vec Complex → Vec Complex → Prop) (x y : Vec Complex) :=
      ∃ b n, Origin (A T) b ∧ IntrinsicSum (A T) y n b ∧ A T x n
    let ret (T : Vec Complex → Vec Complex → Prop) (x y : Vec Complex) :=
      ((∃ i, T i i) ∧ B T x y) ∨ ((¬ ∃ i, T i i) ∧ A T x y)
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n) ∧
    (¬ ∃ i, A Q i i) ∧ Equivalent Q (B Q) ∧ Equivalent Q (ret Q) ∧
    Equivalent (A Q) (ret (A Q)) ∧
    (∀ x y p z, ContactArea (ContactLevel (A Q)) x y p z ↔ C x y p z) ∧
    (∀ x y p, ∃ z, C x y p z) ∧
    (∀ x y p z, C x y p z → ∃ a, z = scale a p) ∧
    (∃ z t, C e e e z ∧ C e e e t ∧ ¬ Contact.Row Q z t) ∧
    ¬ Concise.ContactInput.datum Q := by
  intro Q e C A B ret
  obtain ⟨_,_,_,point,_,cycle,_,_⟩ := cancel_four
  obtain ⟨off,read,fix,_,same⟩ := rival_return (F:=Complex)
  obtain ⟨sq,cu,diff⟩ := rival_conflict (F:=Complex)
  refine ⟨point,cycle,off,read,fix,?_,same,fun x y p => ⟨_,rival_cube x y p⟩,
    fun _ _ _ _ => rival_factor,⟨_,_,sq,cu,diff⟩,?_⟩
  · have eq (x y : Vec Complex) : A Q x y ↔ A (A Q) x y :=
      ⟨fun h p q z => (same x y p z).trans ((h p q z).trans (same x y q z).symm),
       fun h p q z => (same x y p z).symm.trans ((h p q z).trans (same x y q z))⟩
    exact fun x y => (eq x y).trans
      ⟨fun h => .inr ⟨off,h⟩,fun h => (h.resolve_left (fun a => off a.1)).2⟩
  intro h
  obtain ⟨_,_,_,_,_,total,_⟩ := bare_datum h
  obtain ⟨a,ans⟩ := total e e e
  exact diff (fun t => ((ans _).mp sq t).trans ((ans _).mp cu t).symm)

/-- A closed, nonzero instance with the two tables characterized
    for every candidate pair at the same unit. -/
theorem rival_exists :
    let Q := ClaudeModel.Q (F:=Complex)
    Concise.ContactInput.datum Q ∧
    (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ z = sm (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) p) ∧
    (∃ K L, rax_solution Q pe K L ∧ hs_member K L (∀ U V, rax_solution Q pe U V ↔
      (∀ x y z, U x y z ↔ z = sm (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) pe) ∧
      (∀ x y z, V x y z ↔ (h x y = 𝟙 ∧ z = po) ∨
        (h x y ≠ 𝟙 ∧ pe = sm (((𝟙 + -(h x y)) * (𝟙 + -(h x y))) * (𝟙 + -(h x y))) z)))) ∧
    (∀ U V, rax_solution Q pe U V ↔
      (∀ x y z, U x y z ↔ z = sm (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) pe) ∧
      (∀ x y z, V x y z ↔ (h x y = 𝟙 ∧ z = po) ∨
        (h x y ≠ 𝟙 ∧ pe = sm (((𝟙 + -(h x y)) * (𝟙 + -(h x y))) * (𝟙 + -(h x y))) z))) := by
  intro Q
  obtain ⟨R,N,base⟩ := hs_model_base Complex
  obtain ⟨K,L,sol⟩ := hs_frame_support.mp ⟨po,pf,R,N,base,hs_constructed_closure⟩
  obtain ⟨o,f,M,D,P,w⟩ := (hs_literal_solution.mp sol).1
  have zo := origin_iff'.mp (ra_origin w)
  subst o
  obtain ⟨d,cell⟩ := rival_cell w
  have tables := (bare_tables d).2 pe
  have mark := ((tables K L).mp sol).1
  have unique : ∀ U V, rax_solution Q pe U V ↔
      (∀ x y z, U x y z ↔ z = sm (((𝟙 + h x y) * (𝟙 + h x y)) * (𝟙 + h x y)) pe) ∧
      (∀ x y z, V x y z ↔ (h x y = 𝟙 ∧ z = po) ∨
        (h x y ≠ 𝟙 ∧ pe = sm (((𝟙 + -(h x y)) * (𝟙 + -(h x y))) * (𝟙 + -(h x y))) z)) := by
    intro U V
    apply (tables U V).trans
    constructor
    · rintro ⟨_,a,b⟩
      exact ⟨fun x y z => (a x y z).trans (cell x y pe z),
        fun x y z => (b x y z).trans (rival_reverse w x y z)⟩
    rintro ⟨a,b⟩
    exact ⟨mark,fun x y z => (a x y z).trans (cell x y pe z).symm,
      fun x y z => (b x y z).trans (rival_reverse w x y z).symm⟩
  exact ⟨d,cell,⟨K,L,sol,(hs_member_rule sol _).mp unique⟩,unique⟩

#print axioms rival_four
#print axioms rival_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
