import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d h l p q r s t u x z : X}
variable {A B C E F K N V W Z : X}

/-- The overhead is 2q + F + 3 + 4l. -/
def AbcBucketOverhead (Q : X → X → Prop) (e l q F E : X) : Prop :=
  ∃ a b c d i j m, IntrinsicSum Q l l a ∧ IntrinsicSum Q a a b ∧
    IntrinsicSum Q q q c ∧ IntrinsicSum Q c F d ∧ IntrinsicSum Q d e i ∧
    IntrinsicSum Q i e j ∧ IntrinsicSum Q j e m ∧ IntrinsicSum Q m b E

/-- With F = N + 2, z + p = t and t = Nx + E, the width
    F(z + 1) + K leaves exactly N(x − z) places below h − 2. -/
theorem abc_bucket_width (w : rw_marked Q e o f M D P)
    (hN : rc_count Q e o N) (two : IntrinsicSum Q e e A) (nf : IntrinsicSum Q N A F)
    (zp : IntrinsicSum Q z p t) (zx : Within Q e o z x) (nx : am_mul Q e o N x s)
    (se : IntrinsicSum Q s E t) (over : AbcBucketOverhead Q e l q F E)
    (span : AbcSpan Q e o l p q h u d K)
    (tt : IntrinsicSum Q t t r) (rt : IntrinsicSum Q r t h)
    (Ve : IntrinsicSum Q V e h) (We : IntrinsicSum Q W e V)
    (ze : IntrinsicSum Q z e Z) (fZ : am_mul Q e o F Z B)
    (AK : IntrinsicSum Q B K C) : Within Q e o C W := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨a,b,c,D',i,j,m,ll,aa,qq,cF,di,ij,jm,mb⟩ := over
  obtain ⟨_,P',t',a',b',z',pp,_,pq,t2,ll',aa',db',zK⟩ := span
  have same := law.single ll' ll
  have db := (ag_rows w am_refl
    (law.single ((ag_rows w same same am_refl).mp aa') aa) am_refl).mp db'
  -- Separate the twice-p term in K and the last two places in E.
  obtain ⟨U,cb⟩ := plus c b
  obtain ⟨H,Ue⟩ := plus U e
  have Pc := raq_medial w pq pq pp qq t2
  have PH := az_rotate w (az_rotate w Pc cb db) Ue zK
  obtain ⟨R,bd⟩ := plus b D'
  obtain ⟨T,bi⟩ := plus b i
  have Re := (rc_add_step w di bd).mp bi
  have FU := az_rotate w (an_swap w cF) cb (an_swap w bd)
  have FH := az_rotate w FU Ue Re
  have AT := az_rotate w (an_swap w (az_rotate w ij two jm)) (an_swap w bi) mb
  -- The two copies of z pair with the two copies of p to give r.
  obtain ⟨g,hg,zg⟩ := zx
  obtain ⟨δ,hδ,Ng⟩ := cd_mul w hN hg
  obtain ⟨L,Nz,_⟩ := am_total w (cd_axis w hN) z
  obtain ⟨I,Az,_⟩ := am_total w (cd_axis w (rc_succ (count_one w) two)) z
  obtain ⟨J,Fz,_⟩ := am_total w (ad_axis w fZ) z
  have Lδ := ag_distrib w zg Nz Ng nx
  have LI := ad_right w law nf Nz Az Fz
  have JF := ag_distrib w ze Fz (am_one_right w (ad_axis w fZ)) fZ
  have IP := raq_medial w zp zp ((ri_double w two).mp Az) pp tt
  obtain ⟨D'',JP⟩ := plus J P'
  have Lr := az_rotate w LI IP JP
  have DT := raq_medial w JF PH JP FH AK
  -- Add the unused multiple and recover the two successors up to h.
  obtain ⟨Y,Cδ⟩ := plus C δ
  obtain ⟨S,Tδ⟩ := plus T δ
  obtain ⟨P'',SA⟩ := plus S A
  have DS := az_rotate w DT Tδ Cδ
  have δE := az_rotate w (an_swap w Tδ) (an_swap w AT) SA
  have LP := az_rotate w Lδ δE se
  have PD := az_rotate w (an_swap w LP) Lr (an_swap w rt)
  have AY := az_rotate w (an_swap w SA) (an_swap w DS) PD
  obtain ⟨Y',Ye⟩ := plus Y e
  have Yh := an_swap w (az_rotate w two (an_swap w Ye) AY)
  have YW := rc_injective w Ye We (rc_injective w Yh Ve am_refl)
  exact ⟨δ,hδ,(ag_rows w am_refl am_refl YW).mp Cδ⟩

#print axioms AbcBucketOverhead
#print axioms abc_bucket_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
