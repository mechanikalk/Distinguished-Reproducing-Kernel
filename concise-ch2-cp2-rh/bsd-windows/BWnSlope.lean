import BWnTangent
import BWnFlat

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

/-- Control of the double total's change forces cancellation at the scale n times
    its square root. We use the actual first sum over n and the two
    actual double totals at n and n plus the root. -/
theorem bwn_slope (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (chord : BWnChord Q e o G) (flat : BWnFlat Q e o G) : BWnSlope Q e o G := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,hp,np,price⟩ := bop_price w
  obtain ⟨q,hq,pp⟩ := cd_mul w hp hp
  have nq := aq_live w pp np np
  obtain ⟨k,hk,qm⟩ := cd_mul w hq hm
  have nk := aq_live w qm nq nm
  obtain ⟨b,hb,late⟩ := flat k e hk nk (count_one w) (am_one_live w)
  obtain ⟨c,hc,err⟩ := chord k hk nk
  obtain ⟨d,hd,cc⟩ := cd_mul w hc hc
  obtain ⟨l,bd⟩ := plus b d
  refine ⟨l,count_add w hb hd bd,?_⟩
  intro n r a x y hn nn ln root scan ma ny
  have bn := within_trans w ⟨d,hd,bd⟩ ln
  have cr := root.2.2 c d hc cc (within_trans w ⟨b,hb,an_swap w bd⟩ ln)
  have er := root.2.2 e e (count_one w) am_one_left (be_pos w hn nn)
  have nr : ¬ SameRow Q r o := by
    obtain ⟨v,hv,ev⟩ := er
    exact roc_live w hv (an_swap w ev)
  obtain ⟨i,rr,_⟩ := root.2.1
  obtain ⟨j,rj⟩ := plus r e
  have hj := rc_succ root.1 rj
  obtain ⟨s,hs,jj⟩ := cd_mul w hj hj
  obtain ⟨u,_,pr⟩ := cd_mul w hp (count_mul w root.1 root.1 rr)
  obtain ⟨a₁,ra⟩ := plus r r
  obtain ⟨f₁,g₁,h₁,ss,ff,gs,hu⟩ := price r j s i u root.1 hj
    ⟨a₁,ra,bds_harmonic_add w (bo_inside w) er rj ra⟩ jj rr pr
  have nu := within_trans w (bwn_next w hn root rj jj)
    (within_trans w (show Within Q e o s h₁ from ⟨g₁,
      count_add w (count_add w hs hs ss) (count_add w hs hs ss) ff,an_swap w gs⟩) hu)
  obtain ⟨t,nt⟩ := plus n r
  have ht := count_add w hn root.1 nt
  obtain ⟨z,_,tt⟩ := cd_mul w ht ht
  obtain ⟨v,hv,nv⟩ := cd_mul w hn hn
  obtain ⟨g,_,pv⟩ := cd_mul w hp hv
  obtain ⟨b₁,nb⟩ := plus n n
  obtain ⟨z₁,z₂,z₃,zz,zz',zz'',zg⟩ := price n t z v g hn ht
    ⟨b₁,nb,bds_harmonic_add w (bo_inside w) (bwn_root_le w hn root) nt nb⟩ tt nv pv
  obtain ⟨h,ha,qr⟩ := cd_mul w hq root.1
  have hy := count_mul w hn root.1 ny
  obtain ⟨Y,_,hy'⟩ := cd_mul w ha hy
  obtain ⟨X₁,hx,_⟩ := am_total w (cd_axis w ha) x
  obtain ⟨x₁,rx,_⟩ := am_total w (cd_axis w root.1) x
  obtain ⟨y₁,ry,_⟩ := am_total w (cd_axis w root.1) a
  have kh := am_compose w qm (packet_commute w ry ma rx) (bhc_assoc w qr rx hx)
  have box := bwn_tangent w data hn root nt hk kh tt zz zz' zz''
    (fun v g a y z => late n r r r t v g a y z hn nn bn root am_one_left root.1 (bo_inside w) nt)
    (fun v g u l y z q left right => err n r t r t a v g y₁ u l y z q hn root.1 cr nt root.1
      (bo_inside w) nt scan left right ry)
  obtain ⟨I,hI,nI⟩ := cd_mul w hn (count_mul w root.1 root.1 rr)
  obtain ⟨J,_,pI⟩ := cd_mul w hp hI
  have vJ := be_mono w hn nu nv (packet_commute w pr nI pI)
  have qI := bhc_assoc w qr (packet_commute w ny rr nI) hy'
  have gY := be_mono w hp vJ pv (bhc_assoc w pp pI qI)
  exact be_drop w ha (aq_live w qr nq nr) hy
    (whole_mul w (.inl hm) (bo_signed w data scan) ma) hx hy'
    (be_extent w (within_trans w zg gY) box)

#print axioms bwn_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
