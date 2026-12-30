import RHNineAlgebra
import RHNinePairing

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine


variable {s : Bool} {a b c : F} {x y z u : Pt}

theorem axis_add (a b : F) : add (axis a) (axis b) = axis (plus a b) := rfl
theorem axis_scale (a b : F) : scale a (axis b) = axis (times a b) :=
  Prod.ext rfl (times_zero a)

theorem nine_scale :
    CalMul (CalAxis (E s)) (E s) I O (axis a) x y ↔ y = scale a x := by
  constructor
  · intro m
    obtain ⟨t,eq,h⟩ := nine_mul.mp m
    have same : a=t := congrArg Prod.fst eq
    subst t
    exact h
  exact fun h => nine_mul.mpr ⟨a,rfl,h⟩

/-- Here the cubic can be evaluated on every scalar name. -/
theorem cube (a : F) : times a (times a a) = a := by cases a <;> rfl

theorem nine_shift :
    CalShift (CalAxis (E s)) (E s) I O (axis a) z ↔ z = axis (plus .p a) := by
  let b := plus .p a
  have square : scale b (axis b) = axis (times b b) := axis_scale _ _
  have last : scale b (axis (times b b)) = axis b :=
    (axis_scale _ _).trans (congrArg axis (cube b))
  constructor
  · rintro ⟨i,j,ai,ij,jz⟩
    have eq : i = axis b := (nine_add.mp ai).trans (axis_add .p a)
    subst i
    have sq := (nine_scale.mp ij).trans square
    subst j
    exact (nine_scale.mp jz).trans last
  intro eq
  exact ⟨axis b,_,nine_add.mpr rfl,nine_scale.mpr square.symm,
    nine_scale.mpr (eq.trans last.symm)⟩

theorem scale_one (a : F) (x : Pt) : I = scale a x ↔ a ≠ .z ∧ x = axis a := by
  rcases x with ⟨u,q⟩
  cases u <;> cases q <;> cases a <;> decide

theorem nine_recip :
    CalRecip (CalAxis (E s)) (E s) I O (axis a) z ↔ z = axis a := by
  constructor
  · rintro (⟨ao,zo⟩|m)
    · exact (nine_row.mp zo).trans (nine_row.mp ao).symm
    exact ((scale_one a z).mp (nine_scale.mp m)).2
  rintro rfl
  rcases Decidable.em (a=F.z) with rfl|n
  · exact .inl ⟨nine_row.mpr rfl,nine_row.mpr rfl⟩
  exact .inr (nine_scale.mpr ((scale_one a _).mpr ⟨n,rfl⟩))

theorem additive_inverse (a : F) (b : Pt) :
    O = add (axis a) b ↔ b = axis (neg a) := by
  rcases b with ⟨x,y⟩
  cases a <;> cases x <;> cases y <;> decide

theorem nine_compact :
    CalCompact (CalAxis (E s)) (E s) I O x y z ↔ table false x y z := by
  constructor
  · rintro ⟨a,v,r⟩
    have eq := nine_value.mp v
    subst a
    exact nine_shift.mp r
  exact fun h => ⟨_,nine_value.mpr rfl,nine_shift.mpr h⟩

theorem nine_partner :
    CalPartner (CalAxis (E s)) (E s) I O x y z ↔ table true x y z := by
  constructor
  · rintro ⟨a,b,c,v,n,r,t⟩
    have eq := nine_value.mp v
    subst a
    have neg' := (additive_inverse _ _).mp (nine_add.mp n)
    subst b
    have eq := nine_shift.mp r
    subst c
    exact nine_recip.mp t
  intro h
  exact ⟨_,_,_,nine_value.mpr rfl,nine_add.mpr ((additive_inverse _ _).mpr rfl),
    nine_shift.mpr rfl,nine_recip.mpr h⟩

#print axioms axis_add
#print axioms axis_scale
#print axioms nine_scale
#print axioms cube
#print axioms nine_shift
#print axioms scale_one
#print axioms nine_recip
#print axioms additive_inverse
#print axioms nine_compact
#print axioms nine_partner
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
