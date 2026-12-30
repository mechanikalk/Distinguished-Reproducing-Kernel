import BCvBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}

/-- A column and its reflection have the joint bound
    u (d + i) ≤ u² a + v j. -/
def BCvMirrorHalf (Q : X → X → Prop) (e o u v a d i j : X) : Prop :=
  ∃ h t, am_mul Q e o u a h ∧ IntrinsicSum Q d i t ∧ BCvSide Q e o v u h t j

/-- The complementary first count completes v k. Its two pair counts
    complete v b and v c. Both sides pay for the same intersection j. -/
def BCvMirror (Q : X → X → Prop) (e o u v a b c d i j k : X) : Prop :=
  BCvMirrorHalf Q e o u v a d i j ∧
  ∃ a' d' i' l r s, IntrinsicSum Q a a' l ∧ IntrinsicSum Q d d' r ∧ IntrinsicSum Q i i' s ∧
    am_mul Q e o v k l ∧ am_mul Q e o v b r ∧ am_mul Q e o v c s ∧
    BCvMirrorHalf Q e o u v a' d' i' j

theorem bcv_mirror_zero (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) :
    ∀ a b c d i j k, SameRow Q a o → SameRow Q b o → SameRow Q c o →
      SameRow Q d o → SameRow Q i o → SameRow Q j o → SameRow Q k o →
      BCvMirror Q e o u v a b c d i j k := by
  intro a b c d i j k ao bo co do' io jo ko
  have vz := am_zero_right w (cd_axis w hv)
  have uz := am_zero_right w (cd_axis w hu)
  have side := (bcv_balance_zero w hv hu o o o j o am_refl am_refl am_refl jo am_refl).1
  exact ⟨⟨o,o,am_move w uz am_refl (am_rev ao) am_refl,(rc_add_zero w io).mpr do',side⟩,
    o,o,o,o,o,o,(rc_add_zero w am_refl).mpr ao,(rc_add_zero w am_refl).mpr do',
    (rc_add_zero w am_refl).mpr io,am_move w vz am_refl (am_rev ko) am_refl,
    am_move w vz am_refl (am_rev bo) am_refl,am_move w vz am_refl (am_rev co) am_refl,
    o,o,uz,(rc_add_zero w am_refl).mpr am_refl,side⟩

theorem bcv_mirror_half_add (w : rw_marked Q e o f M D P) {A D' I J : X}
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (left : BCvMirrorHalf Q e o u v a d i j) (right : BCvMirrorHalf Q e o u v b c k l)
    (ab : IntrinsicSum Q a b A) (dc : IntrinsicSum Q d c D')
    (ik : IntrinsicSum Q i k I) (jl : IntrinsicSum Q j l J) :
    BCvMirrorHalf Q e o u v A D' I J := by
  obtain ⟨x,y,ua,di,first⟩ := left
  obtain ⟨s,t,ub,ck,other⟩ := right
  obtain ⟨g,uA,_⟩ := am_total w (cd_axis w hu) A
  obtain ⟨h,yt⟩ := (an_group w).reversible.toProbeSum.total y t
  exact ⟨g,h,uA,bp_grid w di ck yt dc ik,
    bcv_side_add w hv hu first other (ag_distrib w ab ua ub uA) yt jl⟩

theorem bcv_mirror_add (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) :
    ∀ a b c d i j k x y z t l r s A B E F I J K,
      BCvMirror Q e o u v a b c d i j k → BCvMirror Q e o u v x y z t l r s →
      IntrinsicSum Q a x A → IntrinsicSum Q b y B → IntrinsicSum Q c z E →
      IntrinsicSum Q d t F → IntrinsicSum Q i l I → IntrinsicSum Q j r J →
      IntrinsicSum Q k s K → BCvMirror Q e o u v A B E F I J K := by
  rintro a b c d i j k x y z t l r s A B E F I J K
    ⟨left,a',d',i',_,_,_,aa,dd,ii,vk,vb,vc,left'⟩
    ⟨right,x',t',l',_,_,_,xx,tt,ll,vs,vy,vz,right'⟩ ax by' cz dt il jr ks
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨A',ax'⟩ := plus a' x'
  obtain ⟨F',dt'⟩ := plus d' t'
  obtain ⟨I',il'⟩ := plus i' l'
  obtain ⟨p,vK,_⟩ := am_total w (cd_axis w hv) K
  obtain ⟨q,vB,_⟩ := am_total w (cd_axis w hv) B
  obtain ⟨n,vE,_⟩ := am_total w (cd_axis w hv) E
  exact ⟨bcv_mirror_half_add w hu hv left right ax dt il jr,
    A',F',I',p,q,n,bp_grid w aa xx (ag_distrib w ks vk vs vK) ax ax',
    bp_grid w dd tt (ag_distrib w by' vb vy vB) dt dt',
    bp_grid w ii ll (ag_distrib w cz vc vz vE) il il',vK,vB,vE,
    bcv_mirror_half_add w hu hv left' right' ax' dt' il' jr⟩

/-- Since c ≤ u, the unselected b positions cover at most their
    product with u. Rearranging gives u (b + c) ≤ u² + b c. -/
theorem bcv_mirror_overlap (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hc : rc_count Q e o c) (hu : rc_count Q e o u)
    (bc : am_mul Q e o b c j) (bu : Within Q e o b u) (cu : Within Q e o c u)
    (sum : IntrinsicSum Q b c g) (ug : am_mul Q e o u g x)
    (uu : am_mul Q e o u u q) (qj : IntrinsicSum Q q j r) : Within Q e o x r := by
  obtain ⟨t,ht,bt⟩ := bu
  obtain ⟨a,_,ub⟩ := cd_mul w hu hb
  obtain ⟨d,_,uc⟩ := cd_mul w hu hc
  obtain ⟨l,_,tc⟩ := cd_mul w ht hc
  obtain ⟨s,_,tu⟩ := cd_mul w ht hu
  obtain ⟨h,aj⟩ := (an_group w).reversible.toProbeSum.total a j
  have ax := ag_distrib w sum ub uc ug
  have jd := ad_right w (an_group w) bt bc tc uc
  have as' := ag_distrib w bt ub (aq_comm w tu (cd_axis w hu)) uu
  exact bds_harmonic_add w (bo_inside w) (be_mono w ht cu tc tu)
    (defect_assoc w aj jd ax) (bp_swap w as' qj aj)

/-- Multiply the overlap bound by the first count, then use a ≤ v
    on the intersection term alone. -/
theorem bcv_mirror_half (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (hd : rc_count Q e o d) (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (ab : am_mul Q e o a b d) (ac : am_mul Q e o a c i) (bc : am_mul Q e o b c j)
    (av : Within Q e o a v) (bu : Within Q e o b u) (cu : Within Q e o c u) :
    BCvMirrorHalf Q e o u v a d i j := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,sum⟩ := plus b c
  obtain ⟨h,hh,ua⟩ := cd_mul w hu ha
  obtain ⟨t,di⟩ := plus d i
  obtain ⟨t',_,ag⟩ := cd_mul w ha (count_add w hb hc sum)
  have at' := am_move w ag am_refl am_refl ((an_group w).single (ag_distrib w sum ab ac ag) di)
  obtain ⟨x,_,ug⟩ := cd_mul w hu (count_add w hb hc sum)
  obtain ⟨q,hq,uu⟩ := cd_mul w hu hu
  obtain ⟨r,qj⟩ := plus q j
  have le := bcv_mirror_overlap w hb hc hu bc bu cu sum ug uu qj
  obtain ⟨l,_,ut⟩ := cd_mul w hu (count_add w hd hi di)
  obtain ⟨s,_,uh⟩ := cd_mul w hu hh
  obtain ⟨z,_,vj⟩ := cd_mul w hv hj
  obtain ⟨y,sz⟩ := plus s z
  obtain ⟨p,_,aj⟩ := cd_mul w ha hj
  obtain ⟨n,_,ar⟩ := cd_mul w ha (count_add w hq hj qj)
  have ax := packet_commute w ug at' ut
  have aq := packet_commute w uu (aq_comm w ua (cd_axis w ha)) uh
  have pz := be_mono w hj av (aq_comm w aj (cd_axis w hj)) (aq_comm w vj (cd_axis w hj))
  exact ⟨h,t,ua,di,l,s,z,y,ut,uh,vj,sz,within_trans w (be_mono w ha le ax ar)
    (bds_harmonic_add w (bo_inside w) pz (ag_distrib w qj aq aj ar) sz)⟩

theorem bcv_mirror (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (hd : rc_count Q e o d) (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (ab : am_mul Q e o a b d) (ac : am_mul Q e o a c i) (bc : am_mul Q e o b c j)
    (av : Within Q e o a v) (bu : Within Q e o b u) (cu : Within Q e o c u) :
    BCvMirror Q e o u v a b c d i j e := by
  have first := bcv_mirror_half w ha hb hc hd hi hj hu hv ab ac bc av bu cu
  obtain ⟨a',ha',aa⟩ := av
  obtain ⟨d',hd',ab'⟩ := cd_mul w ha' hb
  obtain ⟨i',hi',ac'⟩ := cd_mul w ha' hc
  obtain ⟨r,_,vb⟩ := cd_mul w hv hb
  obtain ⟨s,_,vc⟩ := cd_mul w hv hc
  exact ⟨first,a',d',i',v,r,s,aa,ad_right w (an_group w) aa ab ab' vb,
    ad_right w (an_group w) aa ac ac' vc,am_one_right w (cd_axis w hv),vb,vc,
    bcv_mirror_half w ha' hb hc hd' hi' hj hu hv ab' ac' bc ⟨a,ha,an_swap w aa⟩ bu cu⟩

#print axioms BCvMirrorHalf
#print axioms BCvMirror
#print axioms bcv_mirror_zero
#print axioms bcv_mirror_half_add
#print axioms bcv_mirror_add
#print axioms bcv_mirror_overlap
#print axioms bcv_mirror_half
#print axioms bcv_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
