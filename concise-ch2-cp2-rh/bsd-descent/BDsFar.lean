import BDsDown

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The opposite excursion can be required to occur after any fixed
    cutoff as well as at most n/r. Both orientations use one threshold. -/
def BDsFar (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ m c r d, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o r →
    rc_count Q e o d → ∃ b, rc_count Q e o b ∧ ∀ n u s k j x,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BOTotal Q e o F n u →
      am_mul Q e o n n s → (SameRow Q k m ∨ IntrinsicSum Q k m o) →
      IntrinsicSum Q k j o → am_mul Q e o k u x → Smaller Q e o s x →
        ∃ i l v y z, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Smaller Q e o d i ∧
          am_mul Q e o r i l ∧ Within Q e o l n ∧ BOTotal Q e o F i v ∧
          am_mul Q e o j v y ∧ am_mul Q e o c i z ∧ Smaller Q e o z y

theorem bds_far (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (swing : BDsSwing Q e o F) : BDsFar Q e o F := by
  intro m c r d hm nm hc hr hd
  obtain ⟨a,ha,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hd
  obtain ⟨p,hp,ma⟩ := cd_mul w hm ha
  obtain ⟨q,cp⟩ := (an_group w).reversible.toProbeSum.total c p
  have hq := count_add w hc hp cp
  obtain ⟨b,hb,force⟩ := swing m q r hm nm hq hr
  refine ⟨b,hb,?_⟩
  intro n u s k j x hn nz bn read nn km kj ku large
  obtain ⟨i,l,v,y,t,hi,ni,ri,ln,old,jv,qi,high⟩ :=
    force n u s k j x hn nz bn read nn km kj ku large
  have jm : Box Q e o j m := by
    refine ⟨m,hm,bo_inside w,?_⟩
    rcases km with eq|neg
    · exact .inr ((ag_rows w eq am_refl am_refl).mp kj)
    exact .inl ((an_group w).cancel kj neg am_refl)
  obtain ⟨z,_,ci⟩ := cd_mul w hc hi
  have it := aq_comm w qi (cd_axis w hi)
  have zt := be_mono w hi ⟨p,hp,cp⟩ (aq_comm w ci (cd_axis w hi)) it
  refine ⟨i,l,v,y,z,hi,ni,?_,ri,ln,old,jv,ci,bh_then w zt high⟩
  rcases bds_bound w (.inl hi) hd with di|id'
  · exact di
  have yp := bk_upper w (bq_box_mul w jm (early i v hi ni id' old) jv ma)
  have qt := be_mono w hq (be_pos w hi ni) (am_one_right w (cd_axis w hq)) qi
  exact (read_no_back w high (within_trans w yp (within_trans w ⟨c,hc,an_swap w cp⟩ qt))).elim

#print axioms BDsFar
#print axioms bds_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
