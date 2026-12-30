import BRmPoint
import BRmParts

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

/-- The last block is paid for by the actual triangle at this
    spacing and c n. The same c works for every n and d. -/
theorem brm_price (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ c, rc_count Q e o c ∧ ∀ n d v u x y z, rc_count Q e o n → rc_count Q e o d →
      ¬ SameRow Q d o → BRmEnd Q e o G n d v → BKAt Q e o (BAOnes Q e) n d u →
      am_mul Q e o k v x → am_mul Q e o c n y → IntrinsicSum Q u y z → Box Q e o x z := by
  obtain ⟨c,hc,point⟩ := brm_point w data small hk nk
  refine ⟨c,hc,?_⟩
  rintro n d v u x y z hn hd nd ⟨q,r,t,a,div,re,read,ta⟩ tri kv cn uy
  obtain ⟨_,j,_,s,_,_,B,g,h,_,_,_,alt,re',hs,st,first,last,_,_,_,sg,th,gh⟩ :=
    bk_interpolate w (ba_ones w) hd nd hn tri
  obtain ⟨qj,rr⟩ := residue_unique w hd div alt
  have tt := (an_group w).single ((ag_rows w rr am_refl am_refl).mp re) re'
  have ht := rc_succ div.2.1 re
  have td : Within Q e o t d := ⟨s,hs,an_swap w ((ag_rows w am_refl (am_rev tt) am_refl).mp st)⟩
  obtain ⟨hq,hr,_,l,dq,lr⟩ := div
  obtain ⟨p,hp,cq⟩ := cd_mul w hc hq
  obtain ⟨R,Bp⟩ := (an_group w).reversible.toProbeSum.total B p
  obtain ⟨V,ka,_⟩ := am_total w (cd_axis w hk) a
  have bound := point q j a B V p R hq qj read last ka cq Bp
  obtain ⟨T,_,tp⟩ := cd_mul w ht hp
  obtain ⟨D',_,dp⟩ := cd_mul w hd hp
  obtain ⟨Y,tR,_⟩ := am_total w (cd_axis w ht) R
  have hT := ag_distrib w Bp (am_move w th (am_rev tt) am_refl am_refl) tp tR
  have hg := count_mul w hs (biv_seen w first (fun _ _ hx _ _ val =>
    count_move w hx (am_rev (ba_triangle_scan w val)))).1 sg
  have hu : Within Q e o h u := ⟨g,hg,an_swap w gh⟩
  have dy := be_mono w hc ⟨r,hr,lr⟩ (packet_commute w dq cq dp) cn
  have ty := within_trans w (be_mono w hp td (aq_comm w tp (cd_axis w hp))
    (aq_comm w dp (cd_axis w hp))) dy
  exact be_extent w (bds_harmonic_add w hu ty hT uy)
    (bq_box_mul w (be_self w ht) bound (packet_commute w ka ta kv) tR)

#print axioms brm_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
