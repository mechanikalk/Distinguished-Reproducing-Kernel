import AbcSliceTag

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d j m v z A B G H J V W : X}

/-- Tag zero keeps both summands. Tags one and two retain the first
    or second summand respectively, with y determining the sum (G y) z. -/
def AbcSlicePair (Q : X → X → Prop) (e o z G d a b u x y : X) : Prop :=
  (SameRow Q u o ∧ SameRow Q x a ∧ SameRow Q y b) ∨
  (∃ E c, am_mul Q e o G y E ∧ am_mul Q e o E z c ∧ IntrinsicSum Q a b c ∧
    ((SameRow Q u e ∧ SameRow Q x a) ∨ (SameRow Q u d ∧ SameRow Q x b)))

/-- The two words start at the label j. Their last code is the
    remainder on division by W, while the quotient records the tag. -/
def AbcSliceCode (Q : X → X → Prop) (e o z G d B m W a b j v : X) : Prop :=
  ∃ u x y i t, AbcSlicePair Q e o z G d a b u x y ∧ rc_count Q e o u ∧
    rc_count Q e o i ∧ Smaller Q e o i W ∧ am_mul Q e o W u t ∧ IntrinsicSum Q t i v ∧
    ∃ r, AbcWord Q e o B m x j r ∧ AbcWord Q e o B m y r i

/-- For fixed G and z, the tag and words determine both summands
    and the original label. Cancellation recovers any omitted summand. -/
theorem abc_slice_decode (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (hW : rc_count Q e o W) (two : IntrinsicSum Q e e d)
    (left : AbcSliceCode Q e o z G d B m W a b j v)
    (right : AbcSliceCode Q e o z G d B m W A H J V) (same : SameRow Q v V) :
    SameRow Q a A ∧ SameRow Q b H ∧ SameRow Q j J := by
  obtain ⟨u,x,y,i,t,pair,hu,hi,iW,Wu,ti,words⟩ := left
  obtain ⟨U,X',Y,I,T,other,hU,hI,IW,WU,TI,more⟩ := right
  obtain ⟨uU,iI⟩ := abc_slice_untag w hW hi iW hu hI IW hU Wu ti WU TI same
  obtain ⟨jJ,xX,yY⟩ := abc_label_pair w hB words more iI
  have group := an_group w
  have nd := roc_live w (count_one w) two
  have ne : ¬ SameRow Q d e := fun de => am_one_live w
    (rc_injective w two (group.reversible.toProbeSum.zero (ra_origin w) e).1 de)
  have rows {p q r s : X} (pr : SameRow Q p r) (pq : SameRow Q p q)
      (qs : SameRow Q q s) : SameRow Q r s := am_trans (am_rev pr) (am_trans pq qs)
  rcases pair with ⟨uo,xa,yb⟩ | ⟨E,c,Gy,Ez,sum,tag⟩
  · rcases other with ⟨_,XA,YH⟩ | ⟨_,_,_,_,_,tags⟩
    · exact ⟨rows xa xX XA,rows yb yY YH,jJ⟩
    rcases tags with ⟨Ue,_⟩ | ⟨Ud,_⟩
    · exact (am_one_live w (am_rev (rows uo uU Ue))).elim
    exact (nd (am_rev (rows uo uU Ud))).elim
  rcases other with ⟨Uo,_,_⟩ | ⟨F,C,GY,Fz,add,tag'⟩
  · rcases tag with ⟨ue,_⟩ | ⟨ud,_⟩
    · exact (am_one_live w (rows ue uU Uo)).elim
    exact (nd (rows ud uU Uo)).elim
  have cC := am_congr w Ez Fz (am_congr w Gy GY am_refl yY) am_refl
  rcases tag with ⟨ue,xa⟩ | ⟨ud,xb⟩
  · rcases tag' with ⟨_,XA⟩ | ⟨Ud,_⟩
    · have aA := rows xa xX XA
      exact ⟨aA,group.cancel ((ag_rows w aA am_refl cC).mp sum) add am_refl,jJ⟩
    exact (ne (am_rev (rows ue uU Ud))).elim
  rcases tag' with ⟨Ue,_⟩ | ⟨_,XH⟩
  · exact (ne (rows ud uU Ue)).elim
  have bH := rows xb xX XH
  have Ha := (ag_rows w bH am_refl cC).mp (an_swap w sum)
  exact ⟨group.cancel Ha (an_swap w add) am_refl,bH,jJ⟩

#print axioms AbcSlicePair
#print axioms AbcSliceCode
#print axioms abc_slice_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
