import BYqModel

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
variable {A B R S T U V W J L N : X}
variable {α β δ ζ ξ ι ν ρ σ τ : X}

/-- Removing the common x + y + r from the two square readings
    gives i − x = (z − r) + h (m + a). -/
theorem byr_ord_gap (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y L) (Lz : IntrinsicSum Q L z R) (mm : am_mul Q e o m m R)
    (ry : IntrinsicSum Q r y J) (Ji : IntrinsicSum Q J i S) (aa : am_mul Q e o a a S)
    (mh : IntrinsicSum Q m h a) (ma : IntrinsicSum Q m a s) (hs : am_mul Q e o h s U)
    (rZ : IntrinsicSum Q r ζ z) (xI : IntrinsicSum Q x ι i) : IntrinsicSum Q ζ U ι := by
  have grp := an_group w
  obtain ⟨p,Jx⟩ := grp.reversible.toProbeSum.total J x
  have Lr := bp_swap w (an_swap w ry) Jx (an_swap w xy)
  have pZ := defect_assoc w Lr rZ Lz
  have pI := defect_assoc w Jx xI Ji
  obtain ⟨t,ZU⟩ := grp.reversible.toProbeSum.total ζ U
  have pt := az_rotate w pZ ZU (bp_square_gap w mm aa ma mh hs)
  exact (ag_rows w am_refl am_refl (grp.cancel pt pI am_refl)).mp ZU

/-- Write ζ + τ = ξ and ξ + ι = W. The three ordinate changes
    a W, b ζ and m τ add to n ι because g (ι − ζ) = (m + a) ξ. -/
theorem byr_ord_sum (w : rw_marked Q e o f M D P)
    (mg : IntrinsicSum Q m g b) (ma : IntrinsicSum Q m a s) (ag : IntrinsicSum Q a g n)
    (ZT : IntrinsicSum Q ζ τ ξ) (XI : IntrinsicSum Q ξ ι W) (ZU : IntrinsicSum Q ζ U ι)
    (gU : am_mul Q e o g U V) (sX : am_mul Q e o s ξ V)
    (aW : am_mul Q e o a W L) (bZ : am_mul Q e o b ζ R)
    (mT : am_mul Q e o m τ T) (nI : am_mul Q e o n ι N)
    (RT : IntrinsicSum Q R T J) : IntrinsicSum Q L J N := by
  have grp := an_group w
  obtain ⟨_,aI,_⟩ := am_total w (ad_axis w aW) ι
  obtain ⟨_,aX,_⟩ := am_total w (ad_axis w aW) ξ
  obtain ⟨_,mZ,_⟩ := am_total w (ad_axis w mT) ζ
  obtain ⟨_,mX,_⟩ := am_total w (ad_axis w mT) ξ
  obtain ⟨_,gZ,_⟩ := am_total w (ad_axis w gU) ζ
  obtain ⟨_,gI,_⟩ := am_total w (ad_axis w gU) ι
  have mXgZ := bp_swap w (ad_right w grp mg mZ gZ bZ) RT (ag_distrib w ZT mZ mT mX)
  have aXJ := az_rotate w (an_swap w (ad_right w grp ma mX aX sX)) mXgZ
    (an_swap w (ag_distrib w ZU gZ gU gI))
  exact defect_assoc w (an_swap w (ag_distrib w XI aX aI aW)) aXJ
    (ad_right w grp ag aI gI nI)

/-- The line through the opposite ordinate at x with slope a + g
    contains the point (i,j) forced by the left chord. All three gaps
    are read on the given lines, including when abscissas coincide. -/
theorem byr_ord (w : rw_marked Q e o f M D P)
    (line : BCuChord Q e o A B x u y v z t m d)
    (left : BCuChord Q e o A B r ρ y v i j a c)
    (right : BCuChord Q e o A B r σ z t k l b q)
    (opp : IntrinsicSum Q ρ σ o) (mh : IntrinsicSum Q m h a)
    (mg : IntrinsicSum Q m g b) (rX : IntrinsicSum Q r ξ x)
    (prod : am_mul Q e o h g ξ) (ag : IntrinsicSum Q a g n)
    (un : IntrinsicSum Q u ν o) (base : BPLineAt Q e o o n δ x ν) :
    BPLineAt Q e o o n δ i j := by
  obtain ⟨_,_,_,rm,_,xu,_,zt,L₀,R₀,xy,Lz,mm⟩ := line
  obtain ⟨_,_,_,ra,_,rρ,_,ij,J₀,S₀,ry,Ji,aa⟩ := left
  obtain ⟨_,_,_,rb,_,rσ,zt',_⟩ := right
  obtain ⟨_,_,xo,nx',nd⟩ := base
  have nx := am_move w nx' am_refl (am_rev ((rc_add_zero w am_refl).mp xo)) am_refl
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have onto := grp.reversible.onto
  obtain ⟨ζ,rZ⟩ := onto r z
  obtain ⟨ι,xI⟩ := onto x i
  obtain ⟨s,ma⟩ := plus m a
  obtain ⟨U,hs,_⟩ := am_total w (ad_axis w prod) s
  have ZU := byr_ord_gap w xy Lz mm ry Ji aa mh ma hs rZ xI
  have rs := zr_axis w (zr_add w rm ra ma)
  have rg := zr_axis w (zr_sub w rb rm mg)
  obtain ⟨V,sX,_⟩ := am_total w rs ξ
  have gU := packet_commute w (aq_comm w hs rs) (aq_comm w prod rg) sX
  obtain ⟨τ,ZT⟩ := onto ζ ξ
  obtain ⟨W,XI⟩ := plus ξ ι
  obtain ⟨L,ρL⟩ := onto ρ j
  obtain ⟨R,σR⟩ := onto σ t
  obtain ⟨T,tT⟩ := onto t u
  have aW := bp_line_gap w rρ ij (az_rotate w rX XI xI) ρL
  have bZ := bp_line_gap w rσ zt' rZ σR
  have mT := bp_line_gap w zt xu (defect_assoc w rZ ZT rX) tT
  obtain ⟨J,RT⟩ := plus R T
  obtain ⟨N,nI,_⟩ := am_total w (ad_axis w nx) ι
  have LJ := byr_ord_sum w mg ma ag ZT XI ZU gU sX aW bZ mT nI RT
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ju := bp_grid w opp LJ (zero N).1 ρL (az_rotate w σR RT tT)
  obtain ⟨_,ni,_⟩ := am_total w (ad_axis w nx) i
  exact ⟨i,_,(zero i).2,ni,bp_swap w nd (an_swap w (ro_back w ju un))
    (ag_distrib w xI nx nI ni)⟩

#print axioms byr_ord_gap
#print axioms byr_ord_sum
#print axioms byr_ord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
