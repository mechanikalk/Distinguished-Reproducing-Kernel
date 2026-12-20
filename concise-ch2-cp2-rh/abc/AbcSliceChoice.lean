import AbcSliceDecode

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

variable {A B C E F G T U V : X}

/-- Each product supplies two inputs no larger than c. For the
    remaining factor we use rad(F) ≤ F. -/
theorem abc_slice_choice (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ra : AbcRadical Q e o a A) (rb : AbcRadical Q e o b B)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o) (Fc : Within Q e o F c)
    (GF : am_mul Q e o G F E) (Ez : am_mul Q e o E z c)
    (AB : am_mul Q e o A B T) (AF : am_mul Q e o A F u) (BF : am_mul Q e o B F v)
    (which : SameRow Q p T ∨ SameRow Q p u ∨ SameRow Q p v)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e C) :
    ∃ t x y U V, AbcSlicePair Q e o z G d a b t x y ∧ rc_count Q e o t ∧
      Smaller Q e o t C ∧ rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ Within Q e o x c ∧ Within Q e o y c ∧
      rc_count Q e o U ∧ rc_count Q e o V ∧
      (∀ R, AbcRadical Q e o x R → Within Q e o R U) ∧
      (∀ R, AbcRadical Q e o y R → Within Q e o R V) ∧ am_mul Q e o U V p := by
  obtain ⟨ha,hb,na,nb,_,sum,_⟩ := point
  have ac : Within Q e o a c := ⟨b,hb,sum⟩
  have bc : Within Q e o b c := ⟨a,ha,an_swap w sum⟩
  have hd := rc_succ (count_one w) two
  have dC : Smaller Q e o d C := ⟨e,count_one w,am_one_live w,three⟩
  have least {x y : X} (rad : AbcRadical Q e o x y) :
      ∀ R, AbcRadical Q e o x R → Within Q e o R y :=
    fun _ r' => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (abc_radical_unique w r' rad am_refl)⟩
  have low : ∀ R, AbcRadical Q e o F R → Within Q e o R F :=
    fun _ r' => divisor_within w r'.1 nF ((r'.2 F hF).mpr fun _ _ _ _ pF => pF)
  rcases which with eq|eq|eq
  · have oC : Smaller Q e o o C := ⟨C,rc_succ hd three,roc_live w hd three,
      an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
    exact ⟨o,a,b,A,B,.inl ⟨am_refl,am_refl,am_refl⟩,rc_null am_refl,oC,ha,na,hb,nb,
      ac,bc,ra.1,rb.1,least ra,least rb,am_move w AB am_refl am_refl (am_rev eq)⟩
  · exact ⟨e,a,F,A,F,.inr ⟨E,c,GF,Ez,sum,.inl ⟨am_refl,am_refl⟩⟩,count_one w,
      (abc_slot_split w (rc_succ hd three) (count_one w) (count_one w) two dC).1,ha,na,hF,nF,
      ac,Fc,ra.1,hF,least ra,low,am_move w AF am_refl am_refl (am_rev eq)⟩
  exact ⟨d,b,F,B,F,.inr ⟨E,c,GF,Ez,sum,.inr ⟨am_refl,am_refl⟩⟩,hd,dC,hb,nb,hF,nF,
    bc,Fc,rb.1,hF,least rb,low,am_move w BF am_refl am_refl (am_rev eq)⟩

#print axioms abc_slice_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
