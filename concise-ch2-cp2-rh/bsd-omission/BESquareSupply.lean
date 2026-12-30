import BEBase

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

theorem be_square_rows (w : rw_marked Q e o f M D P)
    (eq : BEEq Q e o p a x y z t)
    (xi : SameRow Q x i) (yj : SameRow Q y j)
    (zk : SameRow Q z k) (tl : SameRow Q t l) : BEEq Q e o p a i j k l := by
  obtain ⟨b,d,s,pz,ay,xb,td⟩ := eq
  exact ⟨b,d,s,am_move w pz am_refl zk am_refl,am_move w ay am_refl yj am_refl,
    (ag_rows w xi am_refl am_refl).mp xb,(ag_rows w tl am_refl am_refl).mp td⟩

/-- A whole displacement determines a whole output at each positive
    index. The witnesses from the three inputs need only agree as rows. -/
theorem be_square_supply (w : rw_marked Q e o f M D P) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hu : Whole Q e o u) :
    ∃ H, BOData Q e o H ∧ BEFilter Q e o p u G H := by
  let Y' := BKStride Q e o G p
  let Z' := BKStride Q e o Y' p
  let H := fun n t => ∃ x y z, G n x ∧ Y' n y ∧ Z' n z ∧ BEEq Q e o p u x y z t
  have hY := bk_stride w out hp np
  have hZ := bk_stride w hY hp np
  have grp := an_group w
  have read : BEFilter Q e o p u G H := by
    rintro n x y z t hn nn nx ny nz ⟨i,j,k,ni,nj,nk,eq⟩
    exact be_square_rows w eq (out.2.2 n n i x hn nn am_refl ni nx)
      (hY.2.2 n n j y hn nn am_refl nj ny)
      (hZ.2.2 n n k z hn nn am_refl nk nz) am_refl
  refine ⟨H,⟨?_,?_,?_⟩,read⟩
  · intro n hn nn
    obtain ⟨x,nx⟩ := out.1 n hn nn
    obtain ⟨y,ny⟩ := hY.1 n hn nn
    obtain ⟨z,nz⟩ := hZ.1 n hn nn
    obtain ⟨l,pz,_⟩ := am_total w (cd_axis w hp) z
    obtain ⟨r,uy,_⟩ := am_total w (am_star_axis w (whole_real w hu)) y
    obtain ⟨s,xl⟩ := grp.reversible.toProbeSum.total x l
    obtain ⟨t,rt⟩ := grp.reversible.onto r s
    exact ⟨t,x,y,z,nx,ny,nz,l,r,s,pz,uy,xl,an_swap w rt⟩
  · rintro n t hn nn ⟨x,y,z,nx,ny,nz,l,r,s,pz,uy,xl,tr⟩
    have hl := whole_mul w (.inl hp) (hZ.2.1 n z hn nn nz) pz
    have hr := whole_mul w hu (hY.2.1 n y hn nn ny) uy
    obtain ⟨d,rd,_⟩ := grp.inverse r
    exact whole_add w (whole_add w (out.2.1 n x hn nn nx) hl xl)
      (whole_neg w hr rd) (ro_back w tr rd)
  rintro n m t v hn nn nm ⟨x,y,z,nx,ny,nz,l,r,s,pz,uy,xl,tr⟩
    ⟨i,j,k,mi,mj,mk,b,d,h,pk,uj,ib,vd⟩
  have xi := out.2.2 n m x i hn nn nm nx mi
  have lb := am_congr w pz pk am_refl (hZ.2.2 n m z k hn nn nm nz mk)
  have rd := am_congr w uy uj am_refl (hY.2.2 n m y j hn nn nm ny mj)
  have sh := grp.single ((ag_rows w xi lb am_refl).mp xl) ib
  exact grp.cancel (an_swap w ((ag_rows w am_refl rd sh).mp tr)) (an_swap w vd) am_refl

#print axioms be_square_rows
#print axioms be_square_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
