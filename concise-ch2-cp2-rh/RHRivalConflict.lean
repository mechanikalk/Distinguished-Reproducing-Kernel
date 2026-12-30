import RHRivalArea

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

/-- A pair of directions perpendicular to y makes the extra
    update invisible. Only the two column factors survive. -/
theorem rival_square (x y p : Vec F) :
    ContactArea (ContactLevel Double.rel) x y p (scale ((𝟙 + h4 x y) * (𝟙 + h4 x y)) p) := by
  obtain ⟨u,nu,uy,_⟩ := missed_pair y zero4
  obtain ⟨v,nv,vy,vu⟩ := missed_pair y u
  apply rival_answer (u:=u) (v:=v) (k:=u) (l:=v)
  · unfold testMinor
    rw [vu,Fld.mul_zero,neg_zero,add0]
    exact ClaudeModel.mul_ne (fun a => nu (h4_definite a)) (fun a => nv (h4_definite a))
  rw [rival_expand,uy,vy]
  fring

theorem rival_factor (h : ContactArea (ContactLevel Double.rel) x y p z) :
    ∃ a, z = scale a p := by
  obtain ⟨u,v,k,l,n,eq⟩ := rival_area.mp h
  exact ⟨_,(rival_cancel n z).symm.trans
    ((congrArg (scale (Fld.inv _)) eq).trans (scale_mul _ _ _))⟩

/-- At the very same diagonal input, both the square and the cube
    answer the contact test and their contact rows are different. -/
theorem rival_conflict :
    let e := e4 (F:=F)
    let C := ContactArea (ContactLevel Double.rel) e e e
    C (scale (twoPower F 2) e) ∧ C (scale (twoPower F 3) e) ∧
    ¬ Contact.Row Double.rel (scale (twoPower F 2) e) (scale (twoPower F 3) e) := by
  intro e C
  have ee : h4 e e = 𝟙 := Double.loop
  have sq := rival_square e e e
  have cu := rival_cube e e e
  have a : twoPower F 2 = (𝟙 + 𝟙) * (𝟙 + 𝟙) := by
    change ((𝟙 : F) + 𝟙) * ((𝟙 + 𝟙) * 𝟙) = _
    fring
  have b : twoPower F 3 = ((𝟙 + 𝟙) * (𝟙 + 𝟙)) * (𝟙 + 𝟙) := by
    change (𝟙 + 𝟙) * twoPower F 2 = _
    rw [a,mulA]
  rw [ee,← a] at sq
  rw [ee,← b] at cu
  refine ⟨sq,cu,fun row => ?_⟩
  have eq := congrArg (fun x => h4 x e) (Double.row_iff.mp row)
  change h4 _ e = h4 _ e at eq
  rw [h4_scale,h4_scale,ee,mul1,mul1] at eq
  exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (double_injective 2 3 eq)))

theorem rival_flat :
    (∀ p q z, ContactArea (ContactLevel Double.rel) x y p z ↔
      ContactArea (ContactLevel Double.rel) x y q z) ↔ 𝟙 + h4 x y = 𝟘 := by
  constructor
  · intro h
    obtain ⟨a,eq⟩ := rival_factor ((h e4 zero4 _).mp (rival_square x y e4))
    rcases Fld.dec (𝟙 + h4 x y) 𝟘 with z|n
    · exact z
    exact (rival_nonzero (ClaudeModel.mul_ne n n) Double.unit_live (eq.trans (rival_blank a))).elim
  intro flat
  have ans (p z : Vec F) : ContactArea (ContactLevel Double.rel) x y p z ↔ z = zero4 := by
    constructor
    · intro h
      obtain ⟨u,v,k,l,n,eq⟩ := rival_area.mp h
      rw [rival_expand,flat,zero_mul,zero_mul,scale_zero] at eq
      exact (rival_cancel n z).symm.trans ((congrArg (scale (Fld.inv _)) eq).trans (rival_blank _))
    rintro rfl
    have c := rival_square x y p
    rw [flat,zero_mul,scale_zero] at c
    exact c
  exact fun p q z => (ans p z).trans (ans q z).symm

#print axioms rival_square
#print axioms rival_factor
#print axioms rival_conflict
#print axioms rival_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
