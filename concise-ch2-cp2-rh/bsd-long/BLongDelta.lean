import BLongError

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

/-- The residue of the discrepancy before introducing any marks.
    For l=pm it is the negative of t m G(p), with t=(p+1)^3.
    This includes the primes of the mask. -/
theorem blong_value (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (pr : IntrinsicSum Q p e r) (rr : am_mul Q e o r r n) (nt : am_mul Q e o n r t)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m l)
    (px : G p x) (err : BLongError Q e o G p r n l t E)
    (mx : am_mul Q e o m x i) (ti : am_mul Q e o t i j) (ej : IntrinsicSum Q E j b) :
    BPEven Q e o p b := by
  obtain ⟨z,y,a,C,P',X',Y,V,J,tail,scan,mean,ll,nl,cz,py',ta,xy,ve⟩ := err
  have hr := rc_succ hp.1 pr
  have hn := count_mul w hr hr rr
  have ht := count_mul w hn hr nt
  have hl := count_mul w hp.1 hm pm
  have hz := bo_signed w (bl_at_data w (blong_after w hr) data hn) tail
  have hy := bo_signed w (bo_sum_data w data) scan
  have pl := bhc_signed (show CountDvd Q e o p l from ⟨m,hm,pm⟩)
  have ex := bp_even_times w (bp_even_add w pl pl ll) hz cz
  have ey := bp_even_times w (bp_even_times w pl (.inl hn) (aq_comm w nl (cd_axis w hl))) hy py'
  have hit := bp_even_add w ex ey xy
  obtain ⟨u,ev,ui⟩ := bcn_residue w data hp hm pm px mx mean
  obtain ⟨v,tu,_⟩ := am_total w (cd_axis w ht) u
  obtain ⟨k,hk,pk⟩ := id ev
  have hu := whole_mul w (.inl hp.1) hk pk
  have tv := bp_even_times w ev (.inl ht) (aq_comm w tu (am_star_axis w (whole_real w hu)))
  exact bp_even_diff w hit tv (an_swap w (az_rotate w (ag_distrib w ui tu ti ta) (an_swap w ej) ve))

/-- A depth difference d changes the same discrepancy by
    -t m d modulo p. This reads multiplicity without any choice of
    points, on the very square and clearing used by the bound. -/
theorem blong_delta (w : rw_marked Q e o f M D P) {δ : X}
    (data : BOData Q e o F) (unit : F e e)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o F j H)
    (id' : IntrinsicSum Q i d j)
    (hp : CountPrime Q e o p) (pr : IntrinsicSum Q p e r)
    (rr : am_mul Q e o r r n) (nt : am_mul Q e o n r t)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m l)
    (first : BLongError Q e o G p r n l t E) (second : BLongError Q e o H p r n l t J)
    (md : am_mul Q e o m d v) (tv : am_mul Q e o t v u)
    (ju : IntrinsicSum Q J u s) (ed : IntrinsicSum Q E δ s) : BPEven Q e o p δ := by
  have src := (bo_layer w data left).2
  have dst := (bo_layer w data right).2
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨x,px⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨y,py'⟩ := dst.1 p hp.1 hp.2.1
  have xd := defect_assoc w (bo_prime w data unit left hp pa px)
    id' (bo_prime w data unit right hp pa py')
  have hr := rc_succ hp.1 pr
  have ht := count_mul w (count_mul w hr hr rr) hr nt
  obtain ⟨b,mx,_⟩ := am_total w (cd_axis w hm) x
  obtain ⟨c,my,_⟩ := am_total w (cd_axis w hm) y
  obtain ⟨g,tb,_⟩ := am_total w (cd_axis w ht) b
  obtain ⟨h,tc,_⟩ := am_total w (cd_axis w ht) c
  have gu := ag_distrib w (ag_distrib w xd mx md my) tb tv tc
  obtain ⟨A,eg⟩ := plus E g
  obtain ⟨B,jh⟩ := plus J h
  have f₁ := blong_value w src hp pr rr nt hm pm px first mx tb eg
  have f₂ := blong_value w dst hp pr rr nt hm pm py' second my tc jh
  have sg := defect_assoc w ju (an_swap w gu) jh
  exact bp_even_diff w f₂ f₁ (an_swap w (bp_swap w ed sg eg))

#print axioms blong_value
#print axioms blong_delta
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
