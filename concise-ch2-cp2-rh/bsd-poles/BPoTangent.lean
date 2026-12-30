import BPoTangentLine
import BPoTangentClear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n j A B x y a b : X}

/-- The third position of the tangent has an odd reading at the
    enlarged scale b g. Indeed g (b m²) is an odd square, and the
    other two positions together contribute the even reading g (a+a). -/
theorem bpo_tangent (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (nn : am_mul Q e o n n j) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (hb : Whole Q e o b) (eb : BPEven Q e o n b)
    (bx : am_mul Q e o b x a) (ha : Whole Q e o a) (oa : ¬ BPEven Q e o n a) :
    ∃ z g d t H, BULine Q e o A B x x z ∧ BPEven Q e o n g ∧
      Whole Q e o H ∧ ¬ BPEven Q e o n H ∧ am_mul Q e o j H g ∧
      am_mul Q e o b g d ∧ am_mul Q e o d z t ∧ Whole Q e o t ∧ ¬ BPEven Q e o n t := by
  obtain ⟨L,C,Y,H,bb,bL,yy,CY,hH,odd,ny⟩ :=
    bpo_tangent_scale w prime hA hB pt hb eb bx ha oa
  obtain ⟨z,m,l,u,h,p,line,xl,lz,mm,form,yp,mp⟩ := bpo_tangent_line w hA hB pt ny
  obtain ⟨R,Lh,hR,oR⟩ := bpo_tangent_lead w two prime hA hb eb bx ha oa bb form
  obtain ⟨g,v,T,hg,eg,jH,bu,gv,RR⟩ :=
    bpo_tangent_clear w two prime nn bb bL yy CY hH yp mp mm Lh
  have grp := an_group w
  obtain ⟨d,bg,_⟩ := am_total w (ad_axis w bx) g
  have gb := aq_comm w bg (ad_axis w gv)
  obtain ⟨r,bl,_⟩ := am_total w (ad_axis w bx) l
  have hr := whole_add w ha ha (ag_distrib w xl bx bx bl)
  obtain ⟨s,gr,_⟩ := am_total w (ad_axis w gv) r
  obtain ⟨t,dz,_⟩ := am_total w (am_star_axis w (whole_real w (whole_mul w hb hg bg))) z
  have sum := ag_distrib w lz (am_compose w gb bl gr) dz (am_compose w gb bu gv)
  obtain ⟨i,si⟩ := grp.reversible.onto s o
  have ht := whole_add w (whole_mul w hR hR RR) (whole_neg w (whole_mul w hg hr gr) si)
    (ro_back w (an_swap w sum) si)
  exact ⟨z,g,d,t,H,line,eg,hH,odd,jH,bg,dz,ht,fun ev => bp_odd_product w prime hR hR oR oR RR
    (bp_even_add w (bp_even_times w eg hr gr) ev sum)⟩

#print axioms bpo_tangent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
