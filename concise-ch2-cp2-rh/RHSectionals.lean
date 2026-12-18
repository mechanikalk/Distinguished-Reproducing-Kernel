import RHTangentForm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- The signed sum of the two products of metric readings. -/
def SpaceValue (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v l s : X) :=
  ∃ a b c d i k t, TangentPair Q e o sign x y u j a ∧ TangentPair Q e o sign x y v l b ∧
    TangentPair Q e o sign x y v j c ∧ TangentPair Q e o sign x y u l d ∧
    am_mul Q e o a b i ∧ am_mul Q e o c d k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s

/-- The crossed term is the scalar norm of the mixed reading.
    A regular chart follows from the supplied first response. -/
theorem space_bisection (w : rw_marked Q e o f M D P)
    (hu : TangentPair Q e o sign x x u u a) (hv : TangentPair Q e o sign x x v v b)
    (hvU : TangentPair Q e o sign x x v u c) :
    SpaceValue Q e o sign x x u u v v s ↔ ∃ i k t, am_mul Q e o a b i ∧
      NormAt Q e o c k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s := by
  constructor
  · rintro ⟨_,_,_,d,i,k,t,uu,vv,vu,uv,ab,cd,ik,ts⟩
    exact ⟨i,k,t,am_move w ab (tangent_unique w uu hu) (tangent_unique w vv hv) am_refl,
      ⟨d,tangent_adjoint w hvU uv,am_move w cd (tangent_unique w vu hvU) am_refl am_refl⟩,
      ik,ts⟩
  rintro ⟨i,k,t,ab,⟨d,star,cd⟩,ik,ts⟩
  have regular := hu
  obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
  obtain ⟨z,uv⟩ := tangent_total w base nd u v
  have dz := am_star_congr w star (tangent_adjoint w hvU uv) am_refl
  exact ⟨a,b,c,z,i,k,t,hu,hv,hvU,uv,ab,am_move w cd am_refl dz am_refl,ik,ts⟩

/-- For one nonzero direction both summands coincide. Its squared
    diagonal reading is nonzero, so the displayed factor is cancellable. -/
theorem space_section (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (nu : ¬ SameRow Q u o) (hu : TangentPair Q e o sign x x u u a)
    (sq : am_mul Q e o a a b) (two : IntrinsicSum Q e e c) :
    ¬ SameRow Q b o ∧ (SpaceValue Q e o sign x x u u u u s ↔
      ∃ t, hs_sign Q o sign c t ∧ am_mul Q e o t b s) := by
  have pa := tangent_positive w base pd nu hu
  have rb := am_closed w sq (tangent_axis w hu)
  have rc := an_sum_axis w am_unit am_unit two
  obtain ⟨l,cb,_⟩ := am_total w rc b
  have bb := ad_right w (an_group w) two am_one_left am_one_left cb
  have bc := aq_comm w cb rb
  have norm : NormAt Q e o a b := ⟨a,ro_self w pa.1,sq⟩
  refine ⟨(ro_times w pa pa sq).2,(space_bisection w hu hu hu).trans ?_⟩
  constructor
  · rintro ⟨i,k,m,ai,ak,ik,ms⟩
    have ib := am_congr w ai sq am_refl am_refl
    have kb := norm_unique w ak norm
    have lm := (an_group w).single bb ((ag_rows w ib kb am_refl).mp ik)
    obtain ⟨t,ct⟩ := hs_sign_total w sign c
    obtain ⟨z,tb,_⟩ := am_total w (hs_sign_axis w rc ct) b
    have zs := hs_sign_unique w (hs_sign_scale w ct bc (aq_comm w tb rb)) ms lm
    exact ⟨t,ct,am_move w tb am_refl am_refl zs⟩
  rintro ⟨t,ct,tb⟩
  exact ⟨b,b,l,sq,norm,bb,hs_sign_scale w ct bc (aq_comm w tb rb)⟩

#print axioms SpaceValue
#print axioms space_bisection
#print axioms space_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
