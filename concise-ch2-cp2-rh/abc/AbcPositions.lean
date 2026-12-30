import AbcEncoded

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

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- Read two totals from the length and code alone. The base used
    for the factors and the three terms do not enter this test. -/
def AbcPositions (Q : X → X → Prop) (e o k l m u v : X) : Prop :=
  ∀ F : X → X → X → X → Prop,
    (∀ i, SameRow Q i o → F i o o o) →
    (∀ i j a b h t x y z r, F i a x y → IntrinsicSum Q i e j →
      CountDivision Q e o k b a h → am_mul Q e o h j t →
      IntrinsicSum Q x t z → IntrinsicSum Q y h r → F j b z r) →
    F l m u v

theorem abc_encoded_positions (enc : AbcEncoded Q e o B k l n s u v m) :
    AbcPositions Q e o k l m u v := by
  intro F start step
  exact enc (fun j _ _ x y A => F j A x y)
    (fun j _ _ jo _ _ => start j jo)
    (fun j i _ _ _ _ _ _ h t x y z r A C prev ji _ _ _ _ _ _ hi xt yh code =>
      step j i A C h t x y z r prev ji code hi xt yh)

def AbcPositionStep (Q : X → X → Prop) (e o k j b z r : X) : Prop :=
  ∃ i a h t x y, rc_count Q e o i ∧ AbcPositions Q e o k i a x y ∧ IntrinsicSum Q i e j ∧
    CountDivision Q e o k b a h ∧ am_mul Q e o h j t ∧
    IntrinsicSum Q x t z ∧ IntrinsicSum Q y h r

theorem abc_positions_cases (pos : AbcPositions Q e o k l m u v) :
    (SameRow Q l o ∧ SameRow Q u o ∧ SameRow Q v o) ∨ AbcPositionStep Q e o k l m u v := by
  refine (pos (fun j b z r => rc_count Q e o j ∧ AbcPositions Q e o k j b z r ∧
    ((SameRow Q j o ∧ SameRow Q z o ∧ SameRow Q r o) ∨ AbcPositionStep Q e o k j b z r))
    ?_ ?_).2.2
  · exact fun j jo => ⟨rc_null jo,fun _ start _ => start j jo,.inl ⟨jo,am_refl,am_refl⟩⟩
  rintro i j a b h t x y z r ⟨hi,prev,_⟩ ij code hj xt yh
  exact ⟨rc_succ hi ij,fun F start step => step i j a b h t x y z r
    (prev F start step) ij code hj xt yh,.inr ⟨i,a,h,t,x,y,hi,prev,ij,code,hj,xt,yh⟩⟩

/-- Decoding one remainder at a time makes the two totals independent
    of representatives and of the heights realizing a pattern. -/
theorem abc_positions_unique (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (left : AbcPositions Q e o k l m u v)
    (right : AbcPositions Q e o k L N U V) (ll : SameRow Q l L) (mn : SameRow Q m N) :
    SameRow Q u U ∧ SameRow Q v V := by
  refine (left (fun i a x y => rc_count Q e o i ∧
    ∀ j b z r, AbcPositions Q e o k j b z r → SameRow Q i j → SameRow Q a b →
      SameRow Q x z ∧ SameRow Q y r) ?_ ?_).2 L N U V right ll mn
  · intro i io
    refine ⟨rc_null io,?_⟩
    intro j b z r other ij _
    rcases abc_positions_cases other with ⟨_,zo,ro⟩ | ⟨_,_,_,_,_,_,hg,_,gj,_⟩
    · exact ⟨am_rev zo,am_rev ro⟩
    exact (roc_live w hg gj (am_trans (am_rev ij) io)).elim
  rintro i j a b h t x y z r ⟨hi,prev⟩ ij code hj xt yh
  refine ⟨rc_succ hi ij,?_⟩
  intro J C Z R other jJ bC
  rcases abc_positions_cases other with ⟨jo,_⟩ | ⟨I,A,H,T,Y,W,_,prior,IJ,div,HJ,YT,WH⟩
  · exact (roc_live w hi ij (am_trans jJ jo)).elim
  obtain ⟨aA,hH⟩ := abc_decode w hk code div bC
  obtain ⟨xY,yW⟩ := prev _ _ _ _ prior (rc_injective w ij IJ jJ) aA
  have tt := am_congr w hj HJ hH jJ
  exact ⟨(an_group w).single ((ag_rows w xY tt am_refl).mp xt) YT,
    (an_group w).single ((ag_rows w yW hH am_refl).mp yh) WH⟩

#print axioms AbcPositions
#print axioms abc_encoded_positions
#print axioms AbcPositionStep
#print axioms abc_positions_cases
#print axioms abc_positions_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
