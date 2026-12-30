import BKCancel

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

theorem bk_halves (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ a d, rc_count Q e o a ∧ rc_count Q e o d ∧
      (SameRow Q d a ∨ IntrinsicSum Q d e a) ∧ IntrinsicSum Q a d n := by
  refine rc_induct hn (fun i => ∃ a d, rc_count Q e o a ∧ rc_count Q e o d ∧
    (SameRow Q d a ∨ IntrinsicSum Q d e a) ∧ IntrinsicSum Q a d i) ?_ ?_
  · intro i io
    exact ⟨o,o,rc_null am_refl,rc_null am_refl,.inl am_refl,(rc_add_zero w am_refl).mpr (am_rev io)⟩
  rintro i j _ ⟨a,d,ha,hd,da,ad⟩ ij
  obtain ⟨b,db⟩ := (an_group w).reversible.toProbeSum.total d e
  have ab := az_rotate w ad db ij
  rcases da with eq|step
  · exact ⟨b,a,rc_succ hd db,ha,.inr ((ag_rows w eq am_refl am_refl).mp db),an_swap w ab⟩
  exact ⟨a,b,ha,rc_succ hd db,.inl ((an_group w).single db step),ab⟩

/-- Compare the sum of the first half of the spacings with the
    negative triangular count. Only the previous layer occurs. -/
def BKBalance (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ k, rc_count Q e o k ∧
      ∀ n a d c t u z v y s, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o k n →
        rc_count Q e o a → rc_count Q e o d → (SameRow Q d a ∨ IntrinsicSum Q d e a) →
        IntrinsicSum Q a d n → IntrinsicSum Q d e c → am_mul Q e o d c t →
        BOScan Q e o (BKAt Q e o F n) o a u → IntrinsicSum Q z z t →
        IntrinsicSum Q u z v → am_mul Q e o m v y → am_mul Q e o n n s → Box Q e o y s

theorem bk_balance (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) :
    BOThin Q e o (BODiv Q e o F) ↔ BKBalance Q e o F := by
  have plus := (an_group w).reversible.toProbeSum.total
  have le : ∀ d a, (SameRow Q d a ∨ IntrinsicSum Q d e a) → Within Q e o d a := by
    rintro d a (da|da)
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr da⟩
    exact ⟨e,count_one w,da⟩
  constructor
  · intro thin m hm nm
    obtain ⟨k,hk,all⟩ := thin m hm nm
    refine ⟨k,hk,?_⟩
    intro n a d c t u z v y s hn nz kn ha hd half ad dc dt partialSum zz uz mv nn
    obtain ⟨x,total⟩ := (bo_sum_data w (bo_sum_data w (bo_repeat_data w data))).1 n hn nz
    obtain ⟨p,_,up,pp⟩ := bk_split w data unit hd ha (le d a half) ad dc dt partialSum total
    obtain ⟨b,two⟩ := plus e e
    obtain ⟨i,bi,_⟩ := am_total w (cd_axis w (rc_succ (count_one w) two)) p
    obtain ⟨j,bj,_⟩ := am_total w (cd_axis w (rc_succ (count_one w) two)) z
    have it := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left bi) pp
    have jt := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left bj) zz
    have pz := (am_cancel w (ri_two_live w two) bi bj).mpr (am_trans it (am_rev jt))
    have xv := (an_group w).single ((ag_rows w am_refl pz am_refl).mp up) uz
    exact all n x y s hn nz kn total (am_move w mv am_refl (am_rev xv) am_refl) nn
  intro balance m hm nm
  obtain ⟨k,hk,all⟩ := balance m hm nm
  refine ⟨k,hk,?_⟩
  intro n v y s hn nz kn total mv nn
  obtain ⟨a,d,ha,hd,half,ad⟩ := bk_halves w hn
  obtain ⟨c,dc⟩ := plus d e
  obtain ⟨t,_,dt⟩ := cd_mul w hd (rc_succ hd dc)
  obtain ⟨u,partialSum⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) ha
  obtain ⟨z,_,uz,zz⟩ := bk_split w data unit hd ha (le d a half) ad dc dt partialSum total
  exact all n a d c t u z v y s hn nz kn ha hd half ad dc dt partialSum zz uz mv nn

#print axioms bk_halves
#print axioms BKBalance
#print axioms bk_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
