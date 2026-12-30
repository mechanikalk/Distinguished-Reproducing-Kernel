import RHQuarterRoute
import RHMatrixSquare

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

variable {g h : X}

/-- Multiplying the two diagonal readings leaves n+m plus nm+1. -/
theorem quarter_minor (w : rw_marked Q e o f M D P)
    (na : IntrinsicSum Q n e a) (mg : IntrinsicSum Q m e g)
    (nm : am_mul Q e o n m r) (sum : IntrinsicSum Q n m s)
    (rp : IntrinsicSum Q r e p) (ag : am_mul Q e o a g z) :
    IntrinsicSum Q s p z := by
  have rn := ad_axis w nm
  obtain ⟨_,ng,_⟩ := am_total w rn g
  have rn' := ag_distrib w mg nm (am_one_right w rn) ng
  have tg := ad_right w (an_group w) na ng am_one_left ag
  exact raq_medial w (an_swap w rn') mg sum rp tg

/-- The two actual basis columns of L*L. MatrixPair lists entries by
    columns, with L = (d,i;1,h) and L* = (d,1;star i,h). -/
def QuarterGram (Q : X → X → Prop) (e o i d h j a c b g : X) :=
  am_star Q e o i j ∧
  MatrixPair Q e o d e j h d i a c ∧ MatrixPair Q e o d e j h e h b g

/-- The lower mixed entry is d+i h. Its conjugate is the upper entry.
    Their product is n+m and the area of the two columns is nm+1. -/
theorem quarter_gram (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (dd : am_star Q e o d d) (hh : am_star Q e o h h)
    (dn : am_mul Q e o d d n) (hm : am_mul Q e o h h m) :
    ∃ j a c b g s r p, QuarterGram Q e o i d h j a c b g ∧
      IntrinsicSum Q n e a ∧ IntrinsicSum Q m e g ∧
      (∃ v, am_mul Q e o i h v ∧ IntrinsicSum Q d v c) ∧
      am_star Q e o c b ∧ am_mul Q e o c b s ∧ IntrinsicSum Q n m s ∧
      am_mul Q e o n m r ∧ IntrinsicSum Q r e p ∧ Area Q e o a c b g p := by
  have rd := am_star_axis w dd
  have rh := am_star_axis w hh
  have ri := turn_axis w hi
  have rn := am_closed w dn rd
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,rj,ij,_⟩ := am_star_total w ri
  obtain ⟨neg,inv⟩ := turn_star w hi ij
  obtain ⟨u,iu,_⟩ := am_total w ri h
  obtain ⟨v,jv,_⟩ := am_total w rj h
  obtain ⟨c,dc⟩ := add d u
  obtain ⟨b,db⟩ := add d v
  obtain ⟨a,na⟩ := add n e
  obtain ⟨g,mg⟩ := add m e
  obtain ⟨s,sum⟩ := add n m
  obtain ⟨cb,prod⟩ := ro_norm_sum w dd hh dn hm sum ij neg inv iu jv dc db
  have gram : QuarterGram Q e o i d h j a c b g :=
    ⟨ij,⟨⟨n,e,dn,inv,na⟩,⟨d,u,am_one_right w rd,iu,dc⟩⟩,
      ⟨⟨d,v,am_one_left,aq_comm w jv rh,db⟩,⟨e,m,am_one_left,hm,an_swap w mg⟩⟩⟩
  obtain ⟨r,nm,_⟩ := am_total w rn m
  obtain ⟨p,rp⟩ := add r e
  obtain ⟨z,ag,_⟩ := am_total w (an_sum_axis w rn am_unit na) g
  have bc := aq_comm w prod (am_star_axis w (am_star_rev w cb))
  exact ⟨j,a,c,b,g,s,r,p,gram,na,mg,⟨u,iu,dc⟩,cb,prod,sum,nm,rp,
    z,s,ag,bc,quarter_minor w na mg nm sum rp ag⟩

/-- Evaluation on arbitrary columns uses the same two basis columns. -/
theorem quarter_gram_apply (w : rw_marked Q e o f M D P)
    (dd : am_star Q e o d d) (hh : am_star Q e o h h)
    (gram : QuarterGram Q e o i d h j a c b g)
    (first : MatrixPair Q e o d i e h x y u v)
    (product : MatrixPair Q e o a c b g x y p q) :
    MatrixPair Q e o d e j h u v p q := by
  obtain ⟨ij,left,right⟩ := gram
  exact matrix_combine w (am_star_axis w dd) am_unit (am_star_axis w (am_star_rev w ij))
    (am_star_axis w hh) left right first.1 first.2 product.1 product.2

#print axioms quarter_minor
#print axioms QuarterGram
#print axioms quarter_gram
#print axioms quarter_gram_apply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
