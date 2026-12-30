import AbcPatternLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d g h i j k l n p y z B I J L N : X}

/-- Start with code i. At slot l multiply the previous product by g^l,
    append g in a block of width h+1, then append h in one place.
    The final place tells the decoder which modulus to use next. -/
def AbcWord (Q : X → X → Prop) (e o B l n i j : X) : Prop :=
  ∀ F : X → X → X → Prop,
    (∀ k a, SameRow Q k o → SameRow Q a e → F k a i) →
    (∀ k l a n j y g p h f d z, F k a j → IntrinsicSum Q k e l →
      rpow_at Q e o g l p → am_mul Q e o p a n →
      rpow_at Q e o B h f → am_mul Q e o B f d →
      CountDivision Q e o d z j g → CountDivision Q e o B y z h → F l n y) →
    F l n j

theorem abc_word_start (lo : SameRow Q l o) (ne : SameRow Q n e) :
    AbcWord Q e o B l n i i :=
  fun _ start _ => start l n lo ne

theorem abc_word_step (prev : AbcWord Q e o B k a i j) (kl : IntrinsicSum Q k e l)
    (gp : rpow_at Q e o g l p) (pa : am_mul Q e o p a n)
    (bf : rpow_at Q e o B h f) (bd : am_mul Q e o B f d)
    (first : CountDivision Q e o d z j g) (last : CountDivision Q e o B y z h) :
    AbcWord Q e o B l n i y :=
  fun F start step => step k l a n j y g p h f d z (prev F start step) kl gp pa bf bd first last

/-- Retain the preceding word when inspecting the final slot. -/
def AbcWordStep (Q : X → X → Prop) (e o B l n i y : X) : Prop :=
  ∃ k a j g p h f d z, rc_count Q e o k ∧ AbcWord Q e o B k a i j ∧
    IntrinsicSum Q k e l ∧ rpow_at Q e o g l p ∧ am_mul Q e o p a n ∧
    rpow_at Q e o B h f ∧ am_mul Q e o B f d ∧
    CountDivision Q e o d z j g ∧ CountDivision Q e o B y z h

theorem abc_word_cases (word : AbcWord Q e o B l n i j) :
    (SameRow Q l o ∧ SameRow Q n e ∧ SameRow Q j i) ∨ AbcWordStep Q e o B l n i j := by
  refine (word (fun k a x => rc_count Q e o k ∧ AbcWord Q e o B k a i x ∧
    ((SameRow Q k o ∧ SameRow Q a e ∧ SameRow Q x i) ∨ AbcWordStep Q e o B k a i x))
    ?_ ?_).2.2
  · exact fun k a ko ae => ⟨rc_null ko,abc_word_start ko ae,.inl ⟨ko,ae,am_refl⟩⟩
  rintro k l a n j y g p h f d z ⟨hk,old,_⟩ kl gp pa bf bd put tag
  exact ⟨rc_succ hk kl,abc_word_step old kl gp pa bf bd put tag,
    .inr ⟨k,a,j,g,p,h,f,d,z,hk,old,kl,gp,pa,bf,bd,put,tag⟩⟩

/-- A change of representative for the block modulus preserves both
    the strict bound on the remainder and the division equation. -/
theorem abc_word_modulus (w : rw_marked Q e o f M D P)
    (db : SameRow Q d b) (read : CountDivision Q e o d z j g) :
    CountDivision Q e o b z j g := by
  obtain ⟨hj,hg,⟨t,ht,nt,gt⟩,x,dj,xg⟩ := read
  exact ⟨hj,hg,⟨t,ht,nt,(ag_rows w am_refl am_refl db).mp gt⟩,
    x,am_move w dj db am_refl am_refl,xg⟩

/-- Equal final codes of equal length determine the same initial row
    and the same product. Decode the position before the factor. -/
theorem abc_word_decode (w : rw_marked Q e o f M D P) (hB : rc_count Q e o B)
    (left : AbcWord Q e o B l n i j) (right : AbcWord Q e o B L N I J)
    (ll : SameRow Q l L) (jj : SameRow Q j J) : SameRow Q i I ∧ SameRow Q n N := by
  refine (left (fun k a x => rc_count Q e o k ∧
    ∀ l n u y, AbcWord Q e o B l n u y → SameRow Q k l → SameRow Q x y →
      SameRow Q i u ∧ SameRow Q a n) ?_ ?_).2 L N I J right ll jj
  · intro k a ko ae
    refine ⟨rc_null ko,?_⟩
    intro l n u y other kl iy
    rcases abc_word_cases other with ⟨_,ne,yu⟩ | ⟨_,_,_,_,_,_,_,_,_,hr,_,rl,_⟩
    · exact ⟨am_trans iy yu,am_trans ae (am_rev ne)⟩
    exact (roc_live w hr rl (am_trans (am_rev kl) ko)).elim
  rintro k l a n j y g p h v d z ⟨hk,prev⟩ kl gp pa bv bd put tag
  refine ⟨rc_succ hk kl,?_⟩
  intro L N u Y other lL yY
  rcases abc_word_cases other with ⟨lo,_⟩ |
    ⟨K,A,R,G,T,H,V,D',Z,_,prior,KL,GT,TA,bV,bD,put',tag'⟩
  · exact (roc_live w hk kl (am_trans lL lo)).elim
  obtain ⟨zZ,hH⟩ := abc_decode w hB tag tag' yY
  have dD := am_congr w bd bD am_refl (rpow_congr w bv bV am_refl hH)
  have hd := count_mul w hB (abc_power_count w hB bv) bd
  obtain ⟨jR,gG⟩ := abc_decode w hd put (abc_word_modulus w (am_rev dD) put') zZ
  obtain ⟨iu,aA⟩ := prev K A u R prior (rc_injective w kl KL lL) jR
  exact ⟨iu,am_congr w pa TA (rpow_congr w gp GT gG lL) aA⟩

#print axioms AbcWord
#print axioms abc_word_start
#print axioms abc_word_step
#print axioms AbcWordStep
#print axioms abc_word_cases
#print axioms abc_word_modulus
#print axioms abc_word_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
