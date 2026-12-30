import BYwBlocks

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A source whose charge is at most half the clearing supplies at
    least r actual entries counted with magnitude at the common cutoff. -/
theorem byw_extend (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) (four : am_mul Q e o b b c)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (cl : am_mul Q e o c l d) (lE : am_mul Q e o l E g)
    (hs : rc_count Q e o s) (ds : Within Q e o d s)
    (hr : rc_count Q e o r) (sr : am_mul Q e o s r u)
    (uu : am_mul Q e o u u n)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mu : Within Q e o m u)
    (hz : rc_count Q e o z) (zz : IntrinsicSum Q z z v) (ve : Within Q e o v E)
    (supply : ∀ a, rc_count Q e o a → ¬ SameRow Q a o →
      IntrinsicSum Q a z E → BYwScale Q e o G q g m a) :
    ∃ H y, BYqPart Q e o G (BYqImage Q e o q m) H ∧ BOScan Q e o H o n y ∧
      Within Q e o r y := by
  have hb := rc_succ (count_one w) two
  have hc := count_mul w hb hb four
  have nb := ri_two_live w two
  have nd := aq_live w cl (aq_live w four nb nb) nl
  have hd := count_mul w hc hl cl
  have hg := count_mul w hl hE lE
  have hu := count_mul w hs hr sr
  have hn := count_mul w hu hu uu
  obtain ⟨a,ha,za⟩ := within_trans w ⟨z,hz,zz⟩ ve
  obtain ⟨A,hA,ba⟩ := cd_mul w hb ha
  have eA := bds_harmonic_add w (bmo_loss_cancel w zz (an_swap w za) ve) (bo_inside w)
    za ((ri_double w two).mp ba)
  have na : ¬ SameRow Q a o := by
    intro ao
    obtain ⟨t,ht,Et⟩ := eA
    exact read_no_back w ⟨E,hE,nE,((an_group w).reversible.toProbeSum.zero (ra_origin w) E).1⟩
      ⟨t,ht,(ag_rows w am_refl am_refl ((am_zero w ba).mpr (.inr ao))).mp Et⟩
  obtain ⟨p,hp,mm⟩ := cd_mul w hm hm
  obtain ⟨i,j,t,k,hi,ni,ii,pj,tn,ct,nk⟩ := byq_tail_scale w two four hp
    (aq_live w mm nm nm) hn (bmo_mul w hm hu mu mu mm uu)
  obtain ⟨x,hx,mi⟩ := cd_mul w hm hi
  have xx := aq_quad w mm ii mi mi pj
  obtain ⟨B,hB,bx⟩ := cd_mul w hb hx
  have uB := byw_root_order w hu hB uu (aq_quad w four xx bx bx ct) nk
  obtain ⟨z₁,hz₁,ax⟩ := cd_mul w ha hx
  obtain ⟨H,y,Y',part,scan,gy,zy⟩ := byw_more w hg (count_mul w hx hx xx) hn tn
    (bo_inside w) (supply a ha na (an_swap w za) i x t z₁ hi ni mi xx ax)
  have hy := byq_count w part scan
  obtain ⟨δ,hδ,dE⟩ := cd_mul w hd hE
  obtain ⟨α,_,δr⟩ := cd_mul w hδ hr
  obtain ⟨β,_,Eu⟩ := cd_mul w hE hu
  obtain ⟨γ,_,cz⟩ := cd_mul w hc hz₁
  obtain ⟨η,_,cY⟩ := cd_mul w hc (count_mul w hg hy gy)
  obtain ⟨ρ,_,dρ⟩ := cd_mul w hd hr
  have dr := be_mono w hr ds (aq_comm w dρ (cd_axis w hr)) (aq_comm w sr (cd_axis w hr))
  have Eρ := bhc_assoc w (aq_comm w dE (cd_axis w hE)) dρ δr
  have cG := bhc_assoc w cl lE dE
  exact ⟨H,y,part,scan,be_order w hδ (aq_live w dE nd nE) hr hy δr
    (am_compose w cG gy cY)
    (within_trans w (be_mono w hE dr Eρ Eu)
      (within_trans w (bmo_mul w hE hB eA uB Eu (aq_quad w four ax ba bx cz))
        (be_mono w hc zy cz cY)))⟩

#print axioms byw_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
