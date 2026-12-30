import BMoSwing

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- One late quadratic violation forces an opposite reading past
    any specified prefix and below any specified fraction of n.
    The exponent and the multiplier are fixed before n. -/
def BMoFar (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ L K B, rc_count Q e o L → IntrinsicSum Q L e K → IntrinsicSum Q L K B →
  ∀ m c r d, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o r →
    rc_count Q e o d → ∃ b, rc_count Q e o b ∧ ∀ n u s k j x,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BOTotal Q e o F n u →
      am_mul Q e o n n s → (SameRow Q k m ∨ IntrinsicSum Q k m o) →
      IntrinsicSum Q k j o → am_mul Q e o k u x → Smaller Q e o s x →
        ∃ i a v y t p z, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Smaller Q e o d i ∧
          am_mul Q e o r i a ∧ Within Q e o a n ∧ BOTotal Q e o F i v ∧
          am_mul Q e o j v y ∧ rc_count Q e o y ∧ rpow_at Q e o y K t ∧
          rpow_at Q e o i B p ∧ am_mul Q e o c p z ∧ Smaller Q e o z t

theorem bmo_far (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (swing : BMoSwing Q e o F) : BMoFar Q e o F := by
  intro L K B hl lk sum m c r d hm nm hc hr hd
  obtain ⟨a,ha,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hd
  obtain ⟨g,hg,ma⟩ := cd_mul w hm ha
  obtain ⟨h,gh,hh⟩ := bmo_pow w hg (rc_succ hl lk)
  obtain ⟨q,ch⟩ := (an_group w).reversible.toProbeSum.total c h
  have hq := count_add w hc hh ch
  obtain ⟨b,hb,force⟩ := swing L K B hl lk sum m q r hm nm hq hr
  refine ⟨b,hb,?_⟩
  intro n u s k j x hn nz bn read nn km kj ku large
  obtain ⟨i,l,v,y,t,p,f',hi,ni,ri,ln,old,jv,hy,yt,ip,qp,high⟩ :=
    force n u s k j x hn nz bn read nn km kj ku large
  have jm : Box Q e o j m := by
    refine ⟨m,hm,bo_inside w,?_⟩
    rcases km with eq|neg
    · exact .inr ((ag_rows w eq am_refl am_refl).mp kj)
    exact .inl ((an_group w).cancel kj neg am_refl)
  have hp := bmo_count w hi ip
  obtain ⟨z,_,cp⟩ := cd_mul w hc hp
  have zf := be_mono w hp ⟨h,hh,ch⟩ (aq_comm w cp (cd_axis w hp)) (aq_comm w qp (cd_axis w hp))
  refine ⟨i,l,v,y,t,p,z,hi,ni,?_,ri,ln,old,jv,hy,yt,ip,cp,bh_then w zf high⟩
  rcases bds_bound w (.inl hi) hd with di|id'
  · exact di
  have yg := bk_upper w (bq_box_mul w jm (early i v hi ni id' old) jv ma)
  have qf := be_mono w hq (be_pos w hp (bmo_live w ni ip)) (am_one_right w (cd_axis w hq)) qp
  exact (read_no_back w high (within_trans w (bmo_mono w hy hg yg yt gh)
    (within_trans w ⟨c,hc,an_swap w ch⟩ qf))).elim

#print axioms BMoFar
#print axioms bmo_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
