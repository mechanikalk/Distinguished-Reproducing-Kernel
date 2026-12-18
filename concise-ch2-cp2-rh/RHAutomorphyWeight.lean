import RHWeightTower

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Multiply the second entry b by the left factor i and the adjoint of
    the right factor j to get a. -/
def EntryScale (Q : X → X → Prop) (e o i j b a : X) :=
  ∃ q l, am_star Q e o j q ∧ am_mul Q e o i q l ∧ am_mul Q e o l b a

/-- Transport an observed entry, retaining its actual value at both ends. -/
def CarriesEntry (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x y u v i j : X) :=
  ∀ b, L u v b → ∃ a, K x y a ∧ EntryScale Q e o i j b a

/-- A phase is a unit scalar with a positive magnitude restoring its factor. -/
def EndpointPhase (Q : X → X → Prop) (e o i p : X) :=
  NormAt Q e o p e ∧ ∃ r, ro_positive Q e o r ∧ am_mul Q e o r p i

theorem endpoint_phase (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ri : Aligned Q e i) (ni : ¬ SameRow Q i o) :
    ∃ p, EndpointPhase Q e o i p ∧ ∀ q, EndpointPhase Q e o i q → q = p := by
  obtain ⟨n,h⟩ := scalar_norm w ri
  obtain ⟨r,p,pr,_,rp,unit,only⟩ := normalize w pin ri ni h
  refine ⟨p,⟨unit,r,pr,rp⟩,?_⟩
  rintro q ⟨uq,s,ps,sq⟩
  exact (only s q ps sq uq).2

/-- Adjoint commutes with every internal counting power. -/
theorem weight_star (w : rw_marked Q e o f M D P)
    (jq : am_star Q e o j q) (jk : rpow_at Q e o j k J) (jt : am_star Q e o J t) :
    rpow_at Q e o q k t := by
  refine rpow_induct jk (fun l u => ∀ v, am_star Q e o u v → rpow_at Q e o q l v) ?_ ?_ t jt
  · intro l u lo ue v uv
    exact rpow_null (am_star_axis w (am_star_rev w jq)) lo (am_star_congr w uv am_star_one ue)
  intro l m u v ul ih lm ju z vz
  obtain ⟨p,_,up,_⟩ := am_star_total w (rpow_axis w ul)
  exact rpow_succ (ih p up) lm (mul_star w ju jq up vz)

theorem entry_power (w : rw_marked Q e o f M D P)
    (scale : EntryScale Q e o i j b a)
    (ik : rpow_at Q e o i k I) (jk : rpow_at Q e o j k J) (bk : rpow_at Q e o b k B) :
    ∃ A, rpow_at Q e o a k A ∧ EntryScale Q e o I J B A := by
  obtain ⟨q,l,jq,iq,lb⟩ := scale
  obtain ⟨t,rt,jt,_⟩ := am_star_total w (rpow_axis w jk)
  obtain ⟨m,it,_⟩ := am_total w (rpow_axis w ik) t
  have lm := (rpow_product w iq ik (weight_star w jq jk jt)).mpr it
  obtain ⟨A,mb,_⟩ := am_total w (am_closed w it rt) B
  exact ⟨A,(rpow_product w lb lm bk).mpr mb,t,m,jt,it,mb⟩

theorem weight_covariance (w : rw_marked Q e o f M D P)
    (move : CarriesEntry Q e o K L x y u v i j)
    (ik : rpow_at Q e o i k I) (jk : rpow_at Q e o j k J) :
    CarriesEntry Q e o (WeightAt Q e o K k) (WeightAt Q e o L k) x y u v I J := by
  rintro B ⟨b,hb,bk⟩
  obtain ⟨a,ha,scale⟩ := move b hb
  obtain ⟨A,ak,change⟩ := entry_power w scale ik jk bk
  exact ⟨A,⟨a,ha,ak⟩,change⟩

theorem phase_power (w : rw_marked Q e o f M D P)
    (pi : EndpointPhase Q e o i p) (ik : rpow_at Q e o i k I) (pk : rpow_at Q e o p k A) :
    EndpointPhase Q e o I A := by
  obtain ⟨⟨q,pq,unit⟩,r,pr,rp⟩ := pi
  obtain ⟨t,_,at',_⟩ := am_star_total w (rpow_axis w pk)
  obtain ⟨s,_,rs,_⟩ := rpow_total w (ad_axis w rp) (rpow_count ik)
  exact ⟨⟨t,at',(rpow_product w unit pk (weight_star w pq pk at')).mp
    (rpow_unit w (rpow_count pk))⟩,s,rpow_positive w pr rs,(rpow_product w rp rs pk).mp ik⟩

/-- Positive diagonal roots absorb exactly the magnitude of the endpoint. -/
theorem diagonal_covariance (w : rw_marked Q e o f M D P)
    (atx : CarriesEntry Q e o K L x x u u i i)
    (unit : NormAt Q e o p e) (pr : ro_positive Q e o r) (rp : am_mul Q e o r p i)
    (old : DiagonalRoot Q e o L u m) (rm : am_mul Q e o r m l) :
    DiagonalRoot Q e o K x l := by
  obtain ⟨d,hd,pm,mm⟩ := old
  obtain ⟨c,hc,j,n,ij,in',nd⟩ := atx d hd
  obtain ⟨z,rr,_⟩ := am_total w (ad_axis w rp) r
  have ze := norm_mul w ⟨r,ro_self w pr.1,rr⟩ unit rp ⟨j,ij,in'⟩
  have rn := am_move w rr am_refl am_refl
    (am_congr w (am_one_right w (ad_axis w ze)) ze am_refl am_refl)
  exact ⟨c,hc,ro_times w pr pm rm,aq_quad w rn mm rm rm nd⟩

/-- The positive magnitudes pass to the two diagonal roots. Only the
    phases remain on the normalized mixed entry, including when it is zero. -/
theorem amplitude_covariance (w : rw_marked Q e o f M D P)
    (atx : CarriesEntry Q e o K L x x u u i i) (aty : CarriesEntry Q e o K L y y v v j j)
    (move : CarriesEntry Q e o K L x y u v i j)
    (pi : EndpointPhase Q e o i p) (pj : EndpointPhase Q e o j q) :
    CarriesEntry Q e o (Amplitude Q e o K) (Amplitude Q e o L) x y u v p q := by
  obtain ⟨up,r,pr,rp⟩ := pi
  obtain ⟨uq,s,ps,sq⟩ := pj
  rintro b ⟨m,n,t,d,hm,hn,mn,hd,bt⟩
  obtain ⟨c,hc,l,g,jl,il,gd⟩ := move d hd
  obtain ⟨M',rm,_⟩ := am_total w (ad_axis w rp) m
  obtain ⟨N',sn,_⟩ := am_total w (ad_axis w sq) n
  have hM := diagonal_covariance w atx up pr rp hm rm
  have hN := diagonal_covariance w aty uq ps sq hn sn
  obtain ⟨h,rs,_⟩ := am_total w (ad_axis w rp) s
  obtain ⟨T,ht,_⟩ := am_total w (am_closed w rs (ad_axis w sq)) t
  have prod := aq_quad w rs mn rm sn ht
  obtain ⟨k,qk,_⟩ := uq
  obtain ⟨_,star,_⟩ := up
  obtain ⟨z,pk,_⟩ := am_total w (am_star_axis w star) k
  have rz := am_closed w pk (am_star_axis w (am_star_rev w qk))
  have sl := mul_star w sq (ro_self w ps.1) qk jl
  have zg := aq_comm w (aq_quad w rp sl rs pk il) rz
  obtain ⟨a,zb,_⟩ := am_total w rz b
  exact ⟨a,⟨M',N',T,c,hM,hN,prod,hc,aq_quad w zg bt zb ht gd⟩,k,z,qk,pk,zb⟩

theorem weight_amplitude_covariance (w : rw_marked Q e o f M D P)
    (atx : CarriesEntry Q e o K L x x u u i i) (aty : CarriesEntry Q e o K L y y v v j j)
    (move : CarriesEntry Q e o K L x y u v i j)
    (pi : EndpointPhase Q e o i p) (pj : EndpointPhase Q e o j q)
    (ik : rpow_at Q e o i k I) (jk : rpow_at Q e o j k J)
    (pk : rpow_at Q e o p k A) (qk : rpow_at Q e o q k B) :
    CarriesEntry Q e o (Amplitude Q e o (WeightAt Q e o K k))
      (Amplitude Q e o (WeightAt Q e o L k)) x y u v A B :=
  amplitude_covariance w (weight_covariance w atx ik ik) (weight_covariance w aty jk jk)
    (weight_covariance w move ik jk) (phase_power w pi ik pk) (phase_power w pj jk qk)

def EndpointWeights (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x y u v i j : X) :=
  ∃ p q, EndpointPhase Q e o i p ∧ EndpointPhase Q e o j q ∧
    CarriesEntry Q e o (Amplitude Q e o K) (Amplitude Q e o L) x y u v p q ∧
    ∀ k, rc_count Q e o k → ∃ I J A B,
      rpow_at Q e o i k I ∧ rpow_at Q e o j k J ∧ rpow_at Q e o p k A ∧ rpow_at Q e o q k B ∧
      CarriesEntry Q e o (WeightAt Q e o K k) (WeightAt Q e o L k) x y u v I J ∧
      CarriesEntry Q e o (Amplitude Q e o (WeightAt Q e o K k))
        (Amplitude Q e o (WeightAt Q e o L k)) x y u v A B

theorem endpoint_weights (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ri : Aligned Q e i) (ni : ¬ SameRow Q i o) (rj : Aligned Q e j) (nj : ¬ SameRow Q j o)
    (atx : CarriesEntry Q e o K L x x u u i i) (aty : CarriesEntry Q e o K L y y v v j j)
    (move : CarriesEntry Q e o K L x y u v i j) :
    EndpointWeights Q e o K L x y u v i j := by
  obtain ⟨p,pi,_⟩ := endpoint_phase w pin ri ni
  obtain ⟨q,pj,_⟩ := endpoint_phase w pin rj nj
  refine ⟨p,q,pi,pj,amplitude_covariance w atx aty move pi pj,?_⟩
  intro k ck
  obtain ⟨I,_,ik,_⟩ := rpow_total w ri ck
  obtain ⟨J,_,jk,_⟩ := rpow_total w rj ck
  obtain ⟨_,ps,_⟩ := pi.1
  obtain ⟨_,qs,_⟩ := pj.1
  obtain ⟨A,_,pk,_⟩ := rpow_total w (am_star_axis w ps) ck
  obtain ⟨B,_,qk,_⟩ := rpow_total w (am_star_axis w qs) ck
  exact ⟨I,J,A,B,ik,jk,pk,qk,weight_covariance w move ik jk,
    weight_amplitude_covariance w atx aty move pi pj ik jk pk qk⟩

#print axioms EntryScale
#print axioms CarriesEntry
#print axioms EndpointPhase
#print axioms endpoint_phase
#print axioms weight_star
#print axioms entry_power
#print axioms weight_covariance
#print axioms phase_power
#print axioms diagonal_covariance
#print axioms amplitude_covariance
#print axioms weight_amplitude_covariance
#print axioms EndpointWeights
#print axioms endpoint_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
