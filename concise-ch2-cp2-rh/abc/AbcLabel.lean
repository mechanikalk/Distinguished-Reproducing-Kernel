import AbcWord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j l u v A B C F J : X}

/-- The initial row records which two terms of a+b=c were encoded.
    Zero records a,b, the unit records a,c and two records b,c. -/
def AbcLabel (Q : X → X → Prop) (e o B l d a b c j : X) : Prop :=
  IntrinsicSum Q a b c ∧
    ((∃ i, AbcWord Q e o B l a o i ∧ AbcWord Q e o B l b i j) ∨
     (∃ i, AbcWord Q e o B l a e i ∧ AbcWord Q e o B l c i j) ∨
     (∃ i, AbcWord Q e o B l b d i ∧ AbcWord Q e o B l c i j))

/-- Reading the second word recovers the final code of the first.
    Reading that word recovers the initial row as well. -/
theorem abc_label_pair (w : rw_marked Q e o f M D P) (hB : rc_count Q e o B)
    (left : ∃ i, AbcWord Q e o B l a u i ∧ AbcWord Q e o B l b i j)
    (right : ∃ i, AbcWord Q e o B l A v i ∧ AbcWord Q e o B l F i J)
    (jj : SameRow Q j J) : SameRow Q u v ∧ SameRow Q a A ∧ SameRow Q b F := by
  obtain ⟨i,ai,bj⟩ := left
  obtain ⟨I,AI,FJ⟩ := right
  obtain ⟨ii,bF⟩ := abc_word_decode w hB bj FJ am_refl jj
  obtain ⟨uv,aA⟩ := abc_word_decode w hB ai AI am_refl ii
  exact ⟨uv,aA,bF⟩

/-- The three possible initial rows are distinct. Once the pair is
    identified, the sum or cancellation determines the omitted row. -/
theorem abc_label_decode (w : rw_marked Q e o f M D P) (hB : rc_count Q e o B)
    (two : IntrinsicSum Q e e d) (left : AbcLabel Q e o B l d a b c j)
    (right : AbcLabel Q e o B l d A F C J) (jj : SameRow Q j J) :
    SameRow Q a A ∧ SameRow Q b F ∧ SameRow Q c C := by
  have group := an_group w
  have nd := roc_live w (count_one w) two
  have ne : ¬ SameRow Q d e := fun de => am_one_live w
    (rc_injective w two (group.reversible.toProbeSum.zero (ra_origin w) e).1 de)
  obtain ⟨sum,pair⟩ := left
  obtain ⟨sum',other⟩ := right
  rcases pair with ab|ac|bc
  · rcases other with AF|AC|FC
    · obtain ⟨_,aA,bF⟩ := abc_label_pair w hB ab AF jj
      exact ⟨aA,bF,group.single ((ag_rows w aA bF am_refl).mp sum) sum'⟩
    · exact (am_one_live w (am_rev (abc_label_pair w hB ab AC jj).1)).elim
    exact (nd (am_rev (abc_label_pair w hB ab FC jj).1)).elim
  · rcases other with AF|AC|FC
    · exact (am_one_live w (abc_label_pair w hB ac AF jj).1).elim
    · obtain ⟨_,aA,cC⟩ := abc_label_pair w hB ac AC jj
      exact ⟨aA,group.cancel ((ag_rows w aA am_refl cC).mp sum) sum' am_refl,cC⟩
    exact (ne (am_rev (abc_label_pair w hB ac FC jj).1)).elim
  rcases other with AF|AC|FC
  · exact (nd (abc_label_pair w hB bc AF jj).1).elim
  · exact (ne (abc_label_pair w hB bc AC jj).1).elim
  obtain ⟨_,bF,cC⟩ := abc_label_pair w hB bc FC jj
  have Fa := (ag_rows w bF am_refl cC).mp (an_swap w sum)
  exact ⟨group.cancel Fa (an_swap w sum') am_refl,bF,cC⟩

#print axioms AbcLabel
#print axioms abc_label_pair
#print axioms abc_label_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
