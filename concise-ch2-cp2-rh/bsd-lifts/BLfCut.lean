import BLfEdges
import BLfMiddle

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

/-- Commute two count multipliers on a signed input. -/
theorem blf_weight (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hk : rc_count Q e o k)
    (kx : am_mul Q e o k x a) (pa : am_mul Q e o p a y)
    (px : am_mul Q e o p x b) : am_mul Q e o k b y := by
  obtain ⟨g,hg,pk⟩ := cd_mul w hp hk
  obtain ⟨v,gx,_⟩ := am_total w (cd_axis w hg) x
  exact am_move w (bhc_assoc w (aq_comm w pk (cd_axis w hk)) px gx) am_refl am_refl
    (am_congr w (bhc_assoc w pk kx gx) pa am_refl am_refl)

/-- At every sufficiently large quotient q and every spacing p,
    trimming floor(sqrt(q)) from each end costs o(n²) even after
    multiplying the difference by p. No rank or fading premise. -/
theorem blf_cut (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (shift : BWnShift Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ p n q a v l z X N,
        rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
        CountDivision Q e o p n q a → ¬ SameRow Q q o → Within Q e o b q →
        BKAt Q e o G n p v → BWnRoot Q e o q l → rc_count Q e o z →
        IntrinsicSum Q z l q → am_mul Q e o p v X → am_mul Q e o n n N →
        ∃ m Y D W, BLfMiddle Q e o G p a l z m ∧ am_mul Q e o p m Y ∧
          Whole Q e o Y ∧ IntrinsicSum Q Y D X ∧ am_mul Q e o k D W ∧ Box Q e o W N := by
  intro k hk nk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨c,two⟩ := plus e e
  obtain ⟨g,hg,ck⟩ := cd_mul w (rc_succ (count_one w) two) hk
  obtain ⟨b,hb,edges⟩ := blf_edges w data shift g hg (aq_live w ck (ri_two_live w two) nk)
  obtain ⟨B,hB,bb⟩ := cd_mul w hb hb
  refine ⟨B,hB,?_⟩
  intro p n q a v l z X N hp np hn div nq Bq obs root hz zl pv nn
  have bl := root.2.2 b B hb bb Bq
  obtain ⟨d,ll,dq⟩ := root.2.1
  obtain ⟨i,hi,ei⟩ := root.2.2 e e (count_one w) am_one_left (be_pos w div.1 nq)
  have nl := roc_live w hi (an_swap w ei)
  obtain ⟨s,t,L,R,E,m,K,W,I,J,N₁,hs,ae,st,hL,hR,Lm,RE,gL,pK,gE,pI,nn₁,left,right⟩ :=
    edges p n q a z l d v hp np hn div hz root.1 nl bl zl ll dq obs
  have h₁ := blf_whole w data hp hs hz hL
  have h₂ := blf_whole w data hp hs root.1 hR
  have hm := bpo_diff w h₂ h₁ (an_swap w Lm)
  have hE := bpo_diff w ((bk_at_data w data hn).2.1 p v hp np obs) h₂ (an_swap w RE)
  obtain ⟨r,LE⟩ := plus L E
  obtain ⟨Y,pm,_⟩ := am_total w (cd_axis w hp) m
  obtain ⟨D,pr,_⟩ := am_total w (cd_axis w hp) r
  obtain ⟨A,kD,_⟩ := am_total w (cd_axis w hk) D
  have hD := whole_mul w (.inl hp) (whole_add w h₁ hE LE) pr
  refine ⟨m,Y,D,A,⟨s,t,L,R,hs,ae,st,hL,hR,Lm⟩,pm,whole_mul w (.inl hp) hm pm,
    ag_distrib w (az_rotate w (an_swap w Lm) LE RE) pm pr pv,kD,?_⟩
  obtain ⟨U,gr,_⟩ := am_total w (cd_axis w hg) r
  obtain ⟨V,pU,_⟩ := am_total w (cd_axis w hp) U
  have gD := blf_weight w hp hg gr pU pr
  refine bb_middle_half w two hk ck hD (count_mul w hn hn nn) kD gD ?_
  intro T NN
  have eq := am_congr w nn nn₁ am_refl am_refl
  exact be_plus w left right (ag_distrib w (ag_distrib w LE gL gE gr) pK pI pU)
    ((ag_rows w eq eq am_refl).mp NN)

#print axioms blf_weight
#print axioms blf_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
