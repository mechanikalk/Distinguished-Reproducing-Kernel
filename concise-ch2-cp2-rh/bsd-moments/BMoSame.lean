import BMoRead
import BMoMeet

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

/-- For d = n r², a live point at d already belongs at nd.
    Otherwise the denominator calculation would give a square
    divisible by n exactly once after the factor r² is cancelled. -/
theorem bmo_same (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rr : am_mul Q e o r r q) (nq : am_mul Q e o n q d) (nt : am_mul Q e o n d t) :
    BPoFamily Q e o A B n d x ↔ BPoFamily Q e o A B n t x := by
  have hq := count_mul w hr hr rr
  have hd := count_mul w prime.1 hq nq
  constructor
  · rintro ⟨live,u,b,a,dx,hb,bu,ha,oa⟩
    rcases bpo_decide w prime hb with ⟨c,hc,nc⟩|ob
    · obtain ⟨v,tx,_⟩ := am_total w (cd_axis w (count_mul w prime.1 hd nt)) x
      have nu := bhc_assoc w nt dx tx
      exact ⟨live,v,c,a,tx,hc,bhc_assoc w (aq_comm w nc (am_star_axis w (whole_real w hc)))
        nu bu,ha,oa⟩
    obtain ⟨k,db,_⟩ := am_total w (cd_axis w hd) b
    have ed : BPEven Q e o n d := ⟨q,.inl hq,nq⟩
    have bx := am_compose w (aq_comm w db (ad_axis w bu)) dx bu
    obtain ⟨H,z,hH,oH,kH,y,ry,yy⟩ :=
      bpo_denominator w prime hA hB live (whole_mul w (.inl hd) hb db)
        (bp_even_times w ed hb db) bx ha oa
    obtain ⟨m,bH,_⟩ := am_total w (ad_axis w bu) H
    obtain ⟨s,ns,_⟩ := am_total w (cd_axis w prime.1) m
    have dm := bhc_assoc w db bH kH
    have qs := bhc_assoc w (aq_comm w nq (cd_axis w hq)) ns dm
    exact (bpo_odd_square w prime (whole_mul w hb hH bH)
      (bp_odd_product w prime hb hH ob oH bH) ns
      (bp_square_distance w (zr_whole w (.inl hr)) ry nr rr qs yy)).elim
  exact fun hit => ⟨hit.1,bin_layer_sub w prime (.inl hd) nt hit.2⟩

/-- Even when every intersection is unchanged, the signed difference
    is positive at its first supported index from the second pass on. -/
theorem bmo_distinguish (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rr : am_mul Q e o r r q) (nq : am_mul Q e o n q d) (nt : am_mul Q e o n d t)
    (read : BMoRead Q e o n d t i l F H G) (ni : ¬ SameRow Q i o) :
    (∀ C x, BMoPart Q e o A B n d C x ↔ BMoPart Q e o A B n t C x) ∧
    ∃ y, BMoGap Q e o n d t G t y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o := by
  refine ⟨?_,?_⟩
  · intro C x
    have cmp := bmo_same (x:=x) w prime hA hB hr nr rr nq nt
    exact ⟨fun p => ⟨p.1,cmp.mp p.2⟩,fun p => ⟨p.1,cmp.mpr p.2⟩⟩
  obtain ⟨data,_,u,_,hu,eq,_,hit,_⟩ := read
  have hd := count_mul w prime.1 (count_mul w hr hr rr) nq
  have nd := aq_live w nq prime.2.1 (aq_live w rr nr nr)
  obtain ⟨y,ty⟩ := data.1 t (count_mul w prime.1 hd nt) (aq_live w nt prime.2.1 nd)
  have yu := hit y ty
  exact ⟨y,ty,count_move w hu (am_rev yu),fun yo => ni (eq.mp (am_trans (am_rev yu) yo))⟩

#print axioms bmo_same
#print axioms bmo_distinguish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
