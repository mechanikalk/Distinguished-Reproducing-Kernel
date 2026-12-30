import BPoLine
import BPoTangent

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bpo_move (w : rw_marked Q e o f M D P)
    (test : BPoAt Q e o n k x) (xy : SameRow Q x y) : BPoAt Q e o n k y := by
  obtain ⟨u,b,a,kx,rest⟩ := test
  exact ⟨u,b,a,am_move w kx am_refl xy am_refl,rest⟩

theorem bpo_closed (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) :
    BUClosed Q e o A B (BPoFamily Q e o A B n k) := by
  refine ⟨fun _ h => h.1,fun _ _ h xy => ⟨bu_live_move w h.1 xy,bpo_move w h.2 xy⟩,?_⟩
  rintro x y z ⟨⟨_,pt⟩,tx⟩ ⟨⟨_,other⟩,ty⟩ line
  obtain ⟨t,last⟩ := (bu_live_closed w).2.2 x y z ⟨_,pt⟩ ⟨_,other⟩ line
  refine ⟨⟨t,last⟩,?_⟩
  rcases hs_row_cases w x z with eq|ne
  · exact bpo_move w tx eq
  exact bpo_line w two prime hA hB hk ek pt.1 other.1 last.1 tx ty line ne

/-- Choose a clearing b for the point being tested. Tangency now
    reaches the family at 2b. The earlier point cannot belong to it. -/
theorem bpo_drop (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k)
    (hit : BPoFamily Q e o A B n k x) :
    ∃ z l, BULine Q e o A B x x z ∧ Whole Q e o l ∧ BPEven Q e o n l ∧
      BPoFamily Q e o A B n l z ∧ ¬ BPoAt Q e o n l x := by
  obtain ⟨⟨y,pt⟩,u,c,a,kx,hc,cu,ha,oa⟩ := hit
  have rc := ad_axis w cu
  obtain ⟨b,ck,_⟩ := am_total w rc k
  have hb := whole_mul w hc hk ck
  have eb := bp_even_times w ek hc (aq_comm w ck (ad_axis w kx))
  have bx := am_compose w ck kx cu
  obtain ⟨j,_,nn⟩ := cd_mul w prime.1 prime.1
  obtain ⟨z,g,d,t,_,line,⟨q,hq,nq⟩,_,_,_,bg,dz,ht,ot⟩ :=
    bpo_tangent w two prime nn hA hB pt hb eb bx ha oa
  obtain ⟨l,bn,_⟩ := am_total w (ad_axis w bx) n
  have nb := aq_comm w bn (cd_axis w prime.1)
  have hl := whole_mul w hb (.inl prime.1) bn
  have rl := am_star_axis w (whole_real w hl)
  obtain ⟨v,lz,_⟩ := am_total w rl z
  have lq := am_compose w bn nq bg
  have qv := bhc_assoc w (aq_comm w lq (am_star_axis w (whole_real w hq))) lz dz
  refine ⟨z,l,line,hl,⟨b,hb,nb⟩,⟨(bu_live_closed w).2.2 x x z ⟨y,pt⟩ ⟨y,pt⟩ line,
    v,q,t,lz,hq,qv,ht,ot⟩,?_⟩
  rintro ⟨i,j,r,lx,hj,ji,_,no⟩
  exact no (bp_even_times w ⟨a,ha,bhc_assoc w nb bx lx⟩ hj
    (aq_comm w ji (am_closed w lx (zr_axis w pt.1))))

theorem bpo_free (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k)
    (hit : BPoFamily Q e o A B n k x) : BUFree Q e o A B (fun _ => False) x := by
  refine ⟨fun h => h,?_⟩
  intro y xy _
  have hy := xy _ (bpo_closed w two prime hA hB hk ek) (fun _ h => h.elim) hit
  obtain ⟨z,l,line,hl,el,hz,no⟩ := bpo_drop w two prime hA hB hk ek hy
  exact ⟨z,fun _ closed _ yy => closed.2.2 y y z yy yy line,fun h => h,fun zy =>
    no (zy _ (bpo_closed w two prime hA hB hl el) (fun _ h => h.elim) hz).2⟩

#print axioms bpo_move
#print axioms bpo_closed
#print axioms bpo_drop
#print axioms bpo_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
