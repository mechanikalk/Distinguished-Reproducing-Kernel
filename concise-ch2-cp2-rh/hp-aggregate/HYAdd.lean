import HYRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Reverse a sum of three paired readings. -/
theorem hy_reverse (w : rw_marked Q e o f M D P)
    (ax : am_star Q e o a x) (by' : am_star Q e o b y) (cz : am_star Q e o c z)
    (ab : IntrinsicSum Q a b c) : IntrinsicSum Q x y z := by
  obtain ⟨_,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  exact (ag_rows w am_refl am_refl (am_star_congr w (ap_star_add w ax by' ab xy) cz am_refl)).mp xy

theorem hy_seen_add (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    {T : (α → X) → Prop} (one : HOSeen Q e o F T A) (two : HOSeen Q e o F T B')
    (valid : Aligned Q e A'.1)
    (law : ∀ D : X × (α → X), Aligned Q e D.1 → ∀ x y z, HTRead Q e o F A D x →
      HTRead Q e o F B' D y → HTRead Q e o F A' D z → IntrinsicSum Q x y z) :
    HOSeen Q e o F T A' := by
  refine ⟨valid,?_⟩
  intro D rd away t dt
  obtain ⟨_,ad⟩ := ht_read_total (A:=A) (B:=D) w idx one.1 rd
  obtain ⟨_,bd⟩ := ht_read_total (A:=B') (B:=D) w idx two.1 rd
  obtain ⟨_,td⟩ := ht_read_total (A:=A') (B:=D) w idx valid rd
  obtain ⟨_,da⟩ := ht_read_total (A:=D) (B:=A) w idx rd one.1
  obtain ⟨_,db⟩ := ht_read_total (A:=D) (B:=B') w idx rd two.1
  have sum := hy_reverse w (ht_read_star w idx ad da) (ht_read_star w idx bd db)
    (ht_read_star w idx td dt) (law _ rd _ _ _ ad bd td)
  exact am_trans (am_rev ((rc_add_zero w (two.2 _ rd away _ db)).mp sum)) (one.2 _ rd away _ da)

/-- Compare a sum by testing all columns of the given space. -/
def HYPlus (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (U V Y : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∀ B, HTValid Q e B → ∀ x y z, HTPair Q e o F U B x → HTPair Q e o F V B y →
    HTPair Q e o F Y B z → IntrinsicSum Q x y z

theorem hy_right (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ru : HTValid Q e U) (rv : HTValid Q e V) (ry : HTValid Q e Y)
    (plus : HYPlus Q e o F U V Y) (rb : HTValid Q e B)
    (bu : HTPair Q e o F B U a) (bv : HTPair Q e o F B V b)
    (by' : HTPair Q e o F B Y c) : IntrinsicSum Q a b c := by
  obtain ⟨_,ub⟩ := ht_pair_total w idx ru rb
  obtain ⟨_,vb⟩ := ht_pair_total w idx rv rb
  obtain ⟨_,yb⟩ := ht_pair_total w idx ry rb
  exact hy_reverse w (ht_pair_star w idx ub bu) (ht_pair_star w idx vb bv)
    (ht_pair_star w idx yb by') (plus _ rb _ _ _ ub vb yb)

theorem hy_add (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (one : HMCore Q e o F R N U) (two : HMCore Q e o F R N V) :
    ∃ Y, HMCore Q e o F R N Y ∧ HYPlus Q e o F U V Y := by
  have ru := ho_valid one.1
  have rv := ho_valid two.1
  obtain ⟨A,ra,left⟩ := hy_read (U:=U.1) (V:=V.1) w idx choose ru.1 rv.1
  obtain ⟨B,rb,right⟩ := hy_read (U:=U.2) (V:=V.2) w idx choose ru.2 rv.2
  have seen : HOSpace Q e o F R (A,B) :=
    ⟨hy_seen_add w idx one.1.1 two.1.1 ra left,hy_seen_add w idx one.1.2 two.1.2 rb right⟩
  have plus : HYPlus Q e o F U V (A,B) := by
    rintro Z rz x y z ⟨_,_,u,h,uh⟩ ⟨_,_,v,g,vg⟩ ⟨_,_,i,j,ij⟩
    exact raq_medial w (left _ rz.1 _ _ _ u v i) (right _ rz.2 _ _ _ h g j) uh vg ij
  refine ⟨(A,B),hm_join_reads (a:=e) w idx one two seen ?_,plus⟩
  exact fun _ rz _ _ _ zu zv zy => ⟨_,am_one_left,
    hy_right w idx ru rv (ho_valid seen) plus (ho_valid rz) zu zv zy⟩

#print axioms hy_reverse
#print axioms hy_seen_add
#print axioms HYPlus
#print axioms hy_right
#print axioms hy_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
