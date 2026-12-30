import BIvInverse
import BIvPrice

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

/-- Multiply every price by b and add g once per index. -/
theorem biv_scan (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hb : rc_count Q e o b) (hg : rc_count Q e o g)
    (scan : BOScan Q e o H o n h) (hb' : am_mul Q e o h b x)
    (ng : am_mul Q e o n g y) (xy : IntrinsicSum Q x y z) :
    BOScan Q e o (fun i u => ∃ q r, H i q ∧ am_mul Q e o q b r ∧ IntrinsicSum Q r g u)
      o n z := by
  let R := fun i u => ∃ q r, H i q ∧ am_mul Q e o q b r ∧ IntrinsicSum Q r g u
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine (scan (fun i u => Whole Q e o u ∧ ∀ x y z, am_mul Q e o u b x → am_mul Q e o i g y →
    IntrinsicSum Q x y z → BOScan Q e o R o i z) ?_ ?_).2 x y z hb' ng xy
  · intro i u io uo
    refine ⟨.inl (rc_null uo),?_⟩
    intro x y z ub ig xy
    have xo := (am_zero w ub).mpr (.inl uo)
    have yo := (am_zero w ig).mpr (.inl io)
    exact bo_start io (am_trans (am_rev ((rc_add_zero w yo).mp xy)) xo)
  rintro i j u v hi ⟨hu,ih⟩ ij add
  have jo := cd_zero w (rc_succ hi ij) (show SameRow Q o o from am_refl)
  obtain ⟨_,q,jq,uq⟩ := add.resolve_right (fun no => no.1 jo)
  have hq := data.2.1 j q (rc_succ hi ij) (roc_live w hi ij) jq
  refine ⟨whole_add w hu hq uq,?_⟩
  intro x y z vb jg xy
  obtain ⟨a,ba,_⟩ := am_total w (cd_axis w hb) u
  obtain ⟨r,br,_⟩ := am_total w (cd_axis w hb) q
  have ub := aq_comm w ba (am_star_axis w (whole_real w hu))
  have qb := aq_comm w br (am_star_axis w (whole_real w hq))
  obtain ⟨d,_,ig⟩ := cd_mul w hi hg
  obtain ⟨t,ad⟩ := plus a d
  obtain ⟨p,rg⟩ := plus r g
  exact bo_next hi (ih a d t ub ig ad) ij (.inl ⟨jo,p,⟨q,r,jq,qb,rg⟩,
    bp_grid w (ad_right w grp uq ub qb vb) (ad_right w grp ij ig am_one_left jg) xy ad rg⟩)

/-- H has value l/d through n and sum h. The next double total may
    have a finite exception of cost c. Its full contribution is at
    most l*c squares, in addition to h*r squares from the late terms. -/
theorem biv_budget (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (aux : BOData Q e o H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (hc : rc_count Q e o c)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      H i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (scan : BOScan Q e o H o n h)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      BOTotal Q e o (BODiv Q e o F) i u → BEBox Q e o m r i u ∨
        ∀ y, am_mul Q e o m u y → Box Q e o y c)
    (lm : am_mul Q e o l m k) (hr' : am_mul Q e o h r A)
    (lc : am_mul Q e o l c B) (AB : IntrinsicSum Q A B E)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hit : BKAt Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n d v) : BEBox Q e o k E n v := by
  have hk := count_mul w hl hm lm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ha,sq⟩ := cd_mul w hn hn
  obtain ⟨b,hb,ra⟩ := cd_mul w hr ha
  obtain ⟨s,hs,cn⟩ := cd_mul w hc hn
  obtain ⟨g,hg,ls⟩ := cd_mul w hl hs
  have hh := (biv_seen w scan (fun i y hi ni lim iy => (rule i y hi ni lim iy).1)).1
  have hA := count_mul w hh hr hr'
  have hB := count_mul w hl hc lc
  obtain ⟨x,_,Ax⟩ := cd_mul w hA ha
  obtain ⟨y,_,ng⟩ := cd_mul w hn hg
  have Bn := am_compose w lc cn ls
  have Ba := bhc_assoc w Bn sq (aq_comm w ng (cd_axis w hg))
  obtain ⟨z,xy⟩ := plus x y
  have costs := biv_scan w aux hb hg scan (bhc_assoc w hr' ra Ax) ng xy
  obtain ⟨Y,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨B',_,dt⟩ := cd_mul w hd ht
  refine ⟨Y,a,z,kv,sq,?_,biv_remove w data hn hk ht nt d B' _ z v Y hd nd dt ?_ costs hit kv⟩
  · obtain ⟨t,_,Ea⟩ := cd_mul w (count_add w hA hB AB) ha
    exact am_move w Ea am_refl am_refl ((an_group w).single
      (ad_right w (an_group w) AB Ax Ba Ea) xy)
  rintro d y hd nd dn ⟨q,u,dq,qb,ug⟩
  obtain ⟨hq,dl⟩ := rule d q hd nd dn dq
  refine ⟨count_add w (count_mul w hq hb qb) hg ug,?_⟩
  intro _ _ V X read kV
  obtain ⟨j,hj,dm⟩ := cd_mul w hd hm
  obtain ⟨T,jV,_⟩ := am_total w (cd_axis w hj) V
  obtain ⟨Z,_,ds⟩ := cd_mul w hd hs
  obtain ⟨W,bz⟩ := plus b Z
  have bound := biv_price w (bo_repeat_data w data) hm hc hr hn nn test hd nd dn
    read dm jV sq ra cn ds bz
  have qj := bhc_assoc w (aq_comm w dl (cd_axis w hq)) dm lm
  have qZ := bhc_assoc w (aq_comm w dl (cd_axis w hq)) ds ls
  obtain ⟨p,qw,_⟩ := am_total w (cd_axis w hq) W
  have yp := (an_group w).single ug (ag_distrib w bz qb qZ qw)
  exact bq_box_mul w (be_self w hq) bound (bhc_assoc w qj jV kV)
    (am_move w qw am_refl am_refl (am_rev yp))

#print axioms biv_scan
#print axioms biv_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
