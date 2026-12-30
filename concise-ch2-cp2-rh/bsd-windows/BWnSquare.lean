import BWnSquareCover
import BWnSquareError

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

/-- Test the unchanged double totals only at endpoints r². -/
def BWnSquare (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ r n v x y, rc_count Q e o r → ¬ SameRow Q r o →
      Within Q e o b r → am_mul Q e o r r n → BOTotal Q e o G n v →
      am_mul Q e o m v x → am_mul Q e o n n y → Box Q e o x y

/-- At the specified depth the full test is equivalent to the test
    at squares when the row satisfies the uniform chord estimate. -/
theorem bwn_square (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (path : BORepeat Q e o F i G) (chord : BWnChord Q e o G) :
    BOFades Q e o F i ↔ BWnSquare Q e o G := by
  have src := (bo_layer w data path).2
  refine (bo_replace w data data
    (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl) path am_refl).trans ?_
  constructor
  · intro thin m hm nm
    obtain ⟨b,hb,all⟩ := thin m hm nm
    exact ⟨b,hb,fun r n v x y hr nr br rr => all n v x y (count_mul w hr hr rr)
      (aq_live w rr nr nr) (within_trans w br (count_square_bound w hr rr))⟩
  intro test m hm nm
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,hp,np,price⟩ := bop_price w
  obtain ⟨l,hl,pm⟩ := cd_mul w hp hm
  have nl := aq_live w pm np nm
  obtain ⟨b,hb,check⟩ := test l hl nl
  obtain ⟨a,two⟩ := plus e e
  have ha := rc_succ (count_one w) two
  obtain ⟨q,hq,four⟩ := cd_mul w ha ha
  obtain ⟨c,hc,late⟩ := bwn_square_error w src chord hq
    (aq_live w four (ri_two_live w two) (ri_two_live w two)) hl nl
  obtain ⟨d,hd,cover⟩ := bwn_square_cover w two four hb hc
  refine ⟨d,hd,?_⟩
  intro n y x s hn _ dn total my ns
  obtain ⟨k,h,z,t,j,u,hk,nk,bk,kh,kk,hh,hj,ju,zj,hu,cu,zu,uz,width⟩ := cover n hn dn
  have hz := count_mul w hk hk kk
  have hh' := rc_succ hk kh
  have ht := count_mul w hh' hh' hh
  have zt : Within Q e o z t := ⟨u,hu,zu⟩
  have zn : Within Q e o z n := ⟨j,hj,zj⟩
  obtain ⟨r,hr,tr⟩ := cd_mul w ht ht
  obtain ⟨g,_,ps⟩ := cd_mul w hp (count_mul w hn hn ns)
  obtain ⟨e₁,nn⟩ := plus n n
  have span := bds_harmonic_add w zn (within_trans w uz zn) zu nn
  obtain ⟨r₁,r₂,r₃,rr,r12,r23,r3g⟩ := price n t r s g hn ht ⟨e₁,nn,span⟩ tr ns ps
  obtain ⟨a₁,slope⟩ := bo_exists w src (rc_null am_refl) hz
  obtain ⟨v,left⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hz
  obtain ⟨w₁,right⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) ht
  obtain ⟨z₁,_,zz⟩ := cd_mul w hz hz
  have rl := cd_axis w hl
  obtain ⟨v₁,lv,_⟩ := am_total w rl v
  obtain ⟨g₁,lg,_⟩ := am_total w rl w₁
  have lbox := be_extent w (be_both w hz ht zt zz tr)
    (check k z v v₁ z₁ hk nk bk kk left lv zz)
  have rbox := check h t w₁ g₁ r hh' (roc_live w hk kh)
    (within_trans w bk ⟨e,count_one w,kh⟩) hh right lg tr
  obtain ⟨j₁,ja,_⟩ := am_total w (cd_axis w hj) a₁
  obtain ⟨u₁,ua,_⟩ := am_total w (cd_axis w hu) a₁
  obtain ⟨x₁,vj⟩ := plus v j₁
  obtain ⟨x₂,vu⟩ := plus v u₁
  obtain ⟨v₂,err⟩ := grp.reversible.onto x₁ y
  obtain ⟨v₃,last⟩ := grp.reversible.onto x₂ w₁
  obtain ⟨y₂,lv₂,_⟩ := am_total w rl v₂
  obtain ⟨y₃,lv₃,_⟩ := am_total w rl v₃
  have pay := late z u t r hz hu cu zu tr width
  have small := pay j n a₁ v y j₁ x₁ v₂ y₂ hj ju zj slope left total ja vj err lv₂
  have end' := pay u t a₁ v w₁ u₁ x₂ v₃ y₃ hu (bo_inside w) zu slope left right ua vu last lv₃
  obtain ⟨X₁,px,_⟩ := am_total w (cd_axis w hp) x
  exact be_drop w hp np (count_mul w hn hn ns)
    (whole_mul w (.inl hm) (bo_signed w (bo_sum_data w src) total) my) px ps
    (be_extent w r3g (bop_between w hl hj ju hr ja ua vj err vu last lv lv₂ lg lv₃
      (am_compose w pm my px) lbox small rbox end' rr r12 r23 (bo_signed w src slope)))

#print axioms BWnSquare

#print axioms bwn_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
