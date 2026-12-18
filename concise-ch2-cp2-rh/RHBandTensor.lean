import RHBandGridLaws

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

/-- A label in the tensor rule, with index j, and the two witnessed
    complements of j in the ranks k,l. -/
def BandTensor (Q : X → X → Prop) (a k b l j c m : X) :=
  ∃ s u v, IntrinsicSum Q a b s ∧ IntrinsicSum Q s j c ∧
    IntrinsicSum Q j u k ∧ IntrinsicSum Q j v l ∧ IntrinsicSum Q u v m

theorem band_central_total (w : rw_marked Q e o f M D P) (a k : X) :
    ∃ x, CentralWeight Q a k x := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,aa⟩ := add a a
  obtain ⟨x,dk⟩ := add d k
  exact ⟨x,d,aa,dk⟩

theorem band_central_single (w : rw_marked Q e o f M D P)
    (left : CentralWeight Q a k x) (right : CentralWeight Q a k y) : SameRow Q x y := by
  obtain ⟨_,aa,dk⟩ := left
  obtain ⟨_,aa',sk⟩ := right
  have g := an_group w
  exact g.single ((ag_rows w (g.single aa aa') am_refl am_refl).mp dk) sk

theorem band_central_whole (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hk : rc_count Q e o k)
    (weight : CentralWeight Q a k x) : Whole Q e o x := by
  obtain ⟨_,aa,dk⟩ := weight
  exact whole_add w (whole_add w ha ha aa) (.inl hk) dk

/-- Existence for every internal count j bounded by both input ranks. -/
theorem band_tensor_total (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hb : Whole Q e o b)
    (hj : rc_count Q e o j) (jk : Within Q e o j k) (jl : Within Q e o j l) :
    ∃ c m, Whole Q e o c ∧ rc_count Q e o m ∧ BandTensor Q a k b l j c m := by
  obtain ⟨u,hu,ju⟩ := jk
  obtain ⟨v,hv,jv⟩ := jl
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ab⟩ := add a b
  obtain ⟨c,sj⟩ := add s j
  obtain ⟨m,uv⟩ := add u v
  exact ⟨c,m,whole_add w (whole_add w ha hb ab) (.inl hj) sj,
    count_add w hu hv uv,s,u,v,ab,sj,ju,jv,uv⟩

/-- The same sum of weights is realized at every admissible j. The
    proof also works for arbitrary labels whenever the sums exist. -/
theorem band_tensor_weight (w : rw_marked Q e o f M D P)
    (wa : CentralWeight Q a k x) (wb : CentralWeight Q b l y)
    (prod : BandTensor Q a k b l j c m) (xy : IntrinsicSum Q x y z) :
    CentralWeight Q c m z := by
  obtain ⟨p,aa,pk⟩ := wa
  obtain ⟨q,bb,ql⟩ := wb
  obtain ⟨s,_,_,ab,sj,ju,jv,uv⟩ := prod
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,pq⟩ := add p q
  obtain ⟨d,kl⟩ := add k l
  obtain ⟨i,jj⟩ := add j j
  obtain ⟨h,ti⟩ := add t i
  have ss := raq_medial w aa bb ab ab pq
  have cc := raq_medial w ss jj sj sj ti
  have im := raq_medial w ju jv jj uv kl
  exact ⟨h,cc,defect_assoc w ti im (raq_medial w pk ql pq kl xy)⟩

/-- Dualizing sends (a,k) to (-a-k,k). The two weights cancel. -/
theorem band_tensor_dual (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hk : rc_count Q e o k) (wa : CentralWeight Q a k x) :
    ∃ b t d, Whole Q e o b ∧ CentralWeight Q b k t ∧
      IntrinsicSum Q a b d ∧ IntrinsicSum Q d k o ∧ IntrinsicSum Q x t o := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨d,kd⟩ := g.reversible.onto k o
  obtain ⟨b,ab⟩ := g.reversible.onto a d
  obtain ⟨n,an⟩ := g.reversible.onto a o
  have db := ro_back w (an_swap w ab) an
  have hb := whole_add w (whole_neg w (.inl hk) kd) (whole_neg w ha an) db
  obtain ⟨t,wt⟩ := band_central_total w b k
  refine ⟨b,t,d,hb,wt,ab,an_swap w kd,?_⟩
  obtain ⟨p,aa,pk⟩ := wa
  obtain ⟨q,bb,qk⟩ := wt
  obtain ⟨u,pq⟩ := add p q
  obtain ⟨v,kk⟩ := add k k
  have dd := raq_medial w aa bb ab ab pq
  exact raq_medial w pq kk pk qk (an_swap w (raq_neg_add w kd kd kk dd))

/-- On a holomorphic bidegree n+k=m, a=-n, the central weight
    satisfies 2m+x=3k. Both multiplicities use the recovered unit. -/
theorem band_bidegree (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e p) (pe : IntrinsicSum Q p e q)
    (nk : IntrinsicSum Q n k m) (na : IntrinsicSum Q n a o)
    (wa : CentralWeight Q a k x) (mm : IntrinsicSum Q m m d) :
    ∃ t, am_mul Q e o q k t ∧ IntrinsicSum Q d x t := by
  obtain ⟨c,aa,ck⟩ := wa
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨u,nn⟩ := add n n
  obtain ⟨v,kk⟩ := add k k
  obtain ⟨t,vk⟩ := add v k
  have uc := raq_neg_add w na na nn aa
  have uv := raq_medial w nk nk nn kk mm
  exact ⟨t,band_triple w ee pe kk vk,
    raq_medial w uc vk uv ck (g.reversible.toProbeSum.zero g.origin t).1⟩

theorem band_adjacent (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e p) (pe : IntrinsicSum Q p e q)
    (nk : IntrinsicSum Q n k m) (na : IntrinsicSum Q n a o)
    (jl : IntrinsicSum Q j l m) (jb : IntrinsicSum Q j b o)
    (wa : CentralWeight Q a k x) (wb : CentralWeight Q b l y)
    (kl : IntrinsicSum Q k e l) : IntrinsicSum Q x q y := by
  have g := an_group w
  obtain ⟨d,mm⟩ := g.reversible.toProbeSum.total m m
  obtain ⟨t,qt,dx⟩ := band_bidegree w ee pe nk na wa mm
  obtain ⟨s,qs,dy⟩ := band_bidegree w ee pe jl jb wb mm
  have tq := ag_distrib w kl qt (am_one_right w (ad_axis w qt)) qs
  obtain ⟨z,xq⟩ := g.reversible.toProbeSum.total x q
  exact (ag_rows w am_refl am_refl (g.cancel (az_rotate w dx xq tq) dy am_refl)).mp xq

#print axioms BandTensor
#print axioms band_central_total
#print axioms band_central_single
#print axioms band_central_whole
#print axioms band_tensor_total
#print axioms band_tensor_weight
#print axioms band_tensor_dual
#print axioms band_bidegree
#print axioms band_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
