import ParticleCyclicStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare three copies of a proposed reading with the total
    of the three measured values. -/
def CyclicMean (Q : X → X → Prop) (e o t x y z : X) (H' : X → X → Prop) (a : X) : Prop :=
  ∃ i j k u v, H' x i ∧ H' y j ∧ H' z k ∧ IntrinsicSum Q j k u ∧
    IntrinsicSum Q i u v ∧ am_mul Q e o t a v

/-- Every quadratic gives one mean row. The measured cycle preserves
    it, the common unit measures one, and both section operations
    commute with taking the mean. -/
theorem particle_cyclic_mean (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z) :
    (∀ H', PowerSpace Q e o K r H' → ∃ a, Aligned Q e a ∧
      ∀ b, CyclicMean Q e o t x y z H' b ↔ SameRow Q b a) ∧
    (∀ H' I', PowerSpace Q e o K r I' → SectionMove R' H' I' →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ CyclicMean Q e o t x y z I' a) ∧
    (∀ H' : X → X → Prop, H' x e → H' y e → H' z e → CyclicMean Q e o t x y z H' e) ∧
    (∀ H' a s b, CyclicMean Q e o t x y z H' a → am_mul Q e o s a b →
      CyclicMean Q e o t x y z (SectionScale Q e o s H') b) ∧
    (∀ H' I' a b c, CyclicMean Q e o t x y z H' a → CyclicMean Q e o t x y z I' b →
      IntrinsicSum Q a b c → CyclicMean Q e o t x y z (SectionAdd Q H' I') c) := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have cr := rc_succ (count_one w) two
  have nt := roc_live w cr three
  have rt := am_star_axis w (rc_self w (rc_succ cr three))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro H' ph
    obtain ⟨i,hi⟩ := (particle_span w kc two three ph.1 x).1
    obtain ⟨j,hj⟩ := (particle_span w kc two three ph.1 y).1
    obtain ⟨k,hk⟩ := (particle_span w kc two three ph.1 z).1
    obtain ⟨u,jk⟩ := add j k
    obtain ⟨v,iu⟩ := add i u
    have ru := an_sum_axis w (particle_section_aligned w kc ph.1 hj)
      (particle_section_aligned w kc ph.1 hk) jk
    have rv := an_sum_axis w (particle_section_aligned w kc ph.1 hi) ru iu
    obtain ⟨d,rd,_,_,td,_⟩ := am_inverse w rt nt
    obtain ⟨a,dv,_⟩ := am_total w rd v
    obtain ⟨_,ta,_⟩ := am_total w rt a
    have av := am_move w ta am_refl am_refl
      (am_congr w (am_compose w td dv ta) am_one_left am_refl am_refl)
    refine ⟨a,am_closed w dv rv,?_⟩
    intro b
    constructor
    · rintro ⟨_,_,_,_,_,hi',hj',hk',jk',iu',tb⟩
      have ii := particle_section_single w kc two three ph.1 hi' hi
      have jj := particle_section_single w kc two three ph.1 hj' hj
      have kk := particle_section_single w kc two three ph.1 hk' hk
      have uu := law.single ((ag_rows w jj kk am_refl).mp jk') jk
      exact (am_cancel w nt tb av).mpr (law.single ((ag_rows w ii uu am_refl).mp iu') iu)
    intro ba
    exact ⟨i,j,k,u,v,hi,hj,hk,jk,iu,am_move w av am_refl (am_rev ba) am_refl⟩
  · intro H' I' pi move a
    obtain ⟨left,mid,right⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi
      (I':=H') (fun _ _ b edge => move edge b)
    constructor
    · rintro ⟨i,j,k,_,v,hi,hj,hk,jk,iu,ta⟩
      obtain ⟨p,ij⟩ := add i j
      exact ⟨k,i,j,p,v,(right k).mp hk,(left i).mp hi,(mid j).mp hj,
        ij,an_swap w (defect_assoc w ij jk iu),ta⟩
    rintro ⟨i,j,k,_,v,hi,hj,hk,jk,iu,ta⟩
    obtain ⟨p,ki⟩ := add k i
    exact ⟨j,k,i,p,v,(left j).mpr hj,(mid k).mpr hk,(right i).mpr hi,
      ki,az_rotate w jk ki (an_swap w iu),ta⟩
  · intro H' hx hy hz
    exact ⟨e,e,e,r,t,hx,hy,hz,two,an_swap w three,am_one_right w rt⟩
  · rintro H' a s b ⟨i,j,k,u,v,hi,hj,hk,jk,iu,ta⟩ sa
    have rs := ad_axis w sa
    obtain ⟨_,si,_⟩ := am_total w rs i
    obtain ⟨_,sj,_⟩ := am_total w rs j
    obtain ⟨_,sk,_⟩ := am_total w rs k
    obtain ⟨_,su,_⟩ := am_total w rs u
    obtain ⟨_,sv,_⟩ := am_total w rs v
    exact ⟨_,_,_,_,_,⟨i,hi,si⟩,⟨j,hj,sj⟩,⟨k,hk,sk⟩,ag_distrib w jk sj sk su,
      ag_distrib w iu si su sv,raq_cross w sa ta sv⟩
  rintro H' I' a b c ⟨i,j,k,u,_,hi,hj,hk,jk,iu,ta⟩ ⟨l,m,n,p,_,il,im,in',mn,lp',tb⟩ ab
  obtain ⟨_,isum⟩ := add i l
  obtain ⟨_,jsum⟩ := add j m
  obtain ⟨_,ksum⟩ := add k n
  obtain ⟨_,usum⟩ := add u p
  obtain ⟨_,tc,_⟩ := am_total w rt c
  exact ⟨_,_,_,_,_,⟨i,l,hi,il,isum⟩,⟨j,m,hj,im,jsum⟩,⟨k,n,hk,in',ksum⟩,
    raq_medial w jk mn jsum ksum usum,raq_medial w iu lp' isum usum (ag_distrib w ab ta tb tc),tc⟩

#print axioms CyclicMean
#print axioms particle_cyclic_mean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
