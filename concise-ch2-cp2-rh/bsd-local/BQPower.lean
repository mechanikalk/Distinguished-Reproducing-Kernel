import BQRepeat
import BQBoxMul
import BQBoxDiff
import BQBoxTrace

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


variable {g h A B D' E F G H J N R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The second column starts at (1,1) after one update.
    Applying the same rule again reads the calibrated trace. -/
def BQTerms (Q : X → X → Prop) (e o p z T : X) : Prop :=
  NormStep Q e o z p o e e e ∧
  (∃ b, rc_count Q e o b ∧ IntrinsicSum Q b e p ∧ Box Q e o T b) ∧
  (∀ v j, NormStep Q e o z p e e v j → SameRow Q v T) ∧
  (∀ u h v j y l r s, NormStep Q e o z p u h v j → NormStep Q e o z p v j y l →
    am_mul Q e o p u r → am_mul Q e o T v s → IntrinsicSum Q y r s) ∧
  (∀ k, rc_count Q e o k → ∃ u h, BQRepeat Q e o p z k u h) ∧
  ∀ k u h, BQRepeat Q e o p z k u h → ∃ A, rpow_at Q e o p k A ∧ Box Q e o u A

/-- Carry bounds for two consecutive readings. If pA=B, the next
    magnitude is at most (p-1)B + pA = pB. -/
theorem bq_power (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (rz : Aligned Q e z)
    (pz : IntrinsicSum Q p z r) (re : IntrinsicSum Q r e T)
    (hb : rc_count Q e o b) (be : IntrinsicSum Q b e p) (box : Box Q e o T b) :
    BQTerms Q e o p z T := by
  have rp := cd_axis w hp
  have rt := an_sum_axis w (an_sum_axis w rp rz pz) am_unit re
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine ⟨second_start w rz rp,⟨b,hb,be,box⟩,fun _ _ one => continuant_first w one pz re,
    fun _ _ _ _ _ _ _ _ => continuant w pz re,fun _ => bq_repeat w rp rz,?_⟩
  intro k u h walk
  have step := walk (fun k u h => ∃ A B, rpow_at Q e o p k A ∧ am_mul Q e o p A B ∧
      Box Q e o u A ∧ ∀ v j, NormStep Q e o z p u h v j → Box Q e o v B)
  have full : ∃ A B, rpow_at Q e o p k A ∧ am_mul Q e o p A B ∧
      Box Q e o u A ∧ ∀ v j, NormStep Q e o z p u h v j → Box Q e o v B := by
    refine step ?_ ?_
    · intro i io
      refine ⟨e,p,rpow_null rp io am_refl,am_one_right w rp,
        ⟨e,count_one w,⟨o,rc_null am_refl,(zero e).2⟩,.inl am_refl⟩,?_⟩
      intro v j one
      have vt := continuant_first w one pz re
      obtain ⟨a,ha,ab,eq|neg⟩ := box
      · exact ⟨a,ha,within_trans w ab ⟨e,count_one w,be⟩,.inl (am_trans vt eq)⟩
      exact ⟨a,ha,within_trans w ab ⟨e,count_one w,be⟩,.inr ((ag_rows w am_refl vt am_refl).mpr neg)⟩
    rintro i l x a y j ⟨A,B,pow,pA,bx,next⟩ il one
    have by' := next y j one
    obtain ⟨F,pB,_⟩ := am_total w rp B
    refine ⟨B,F,rpow_succ pow il pA,pB,by',?_⟩
    intro v g two
    obtain ⟨c,px,_⟩ := am_total w rp x
    obtain ⟨d,Ty,_⟩ := am_total w rt y
    obtain ⟨s,bB,_⟩ := am_total w (cd_axis w hb) B
    have bp : Box Q e o p p := ⟨p,hp,⟨o,rc_null am_refl,(zero p).2⟩,.inl am_refl⟩
    exact bq_box_diff w (bq_box_mul w box by' Ty bB) (bq_box_mul w bp bx px pA)
      (continuant w pz re one two px Ty) (ad_right w (an_group w) be bB am_one_left pB)
  obtain ⟨A,_,pow,_,bu,_⟩ := full
  exact ⟨A,pow,bu⟩

theorem bq_terms (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (rz : Aligned Q e z) (ep : IntrinsicSum Q e p R) (Rz : IntrinsicSum Q R z T)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (pp : IntrinsicSum Q p p d) (ad : Smaller Q e o a d)
    (at' : IntrinsicSum Q a T p) : BQTerms Q e o p z T := by
  obtain ⟨b,hb,be⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨r,pz⟩ := (an_group w).reversible.toProbeSum.total p z
  have re := an_swap w (az_rotate w ep pz Rz)
  exact bq_power w hp.1 rz pz re hb be (bq_box_trace w ha na hb be pp ad at')

#print axioms BQTerms
#print axioms bq_power
#print axioms bq_terms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
