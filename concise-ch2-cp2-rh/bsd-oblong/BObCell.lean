import BObStep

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

/-- All four entries come from the same d and the same value of G.
    Only the bound on the two remainders uses its magnitude. -/
theorem bob_cell (w : rw_marked Q e o f M D P)
    {d₂ d₃ x₂ y₂ z₂ w₁ u₁ : X}
    (data : BOData Q e o G) {M' R T : X}
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (st : IntrinsicSum Q s e t)
    (rs' : am_mul Q e o r s N) (st' : am_mul Q e o s t M')
    (rr : am_mul Q e o r r R) (tt : am_mul Q e o t t T)
    (Nt : am_mul Q e o N t c) (hg : rc_count Q e o g)
    (price : IntrinsicSum Q c c g ∨ (SameRow Q g o ∧ IntrinsicSum Q e e r))
    (hn : rc_count Q e o n) (nN : IntrinsicSum Q n e N)
    (hm : rc_count Q e o m) (mM : IntrinsicSum Q m e M')
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (one : SameRow Q d d₁) (two : SameRow Q d d₂) (three : SameRow Q d d₃)
    (dx : BLAt Q e o (BLongAfter Q e o r) G n d x)
    (dy : Within Q e o d₁ r ∧ BLongRamp Q e o G s d₁ y)
    (dz : BLAt Q e o (BLongAfter Q e o s) G m d₂ z)
    (dh : BSmSize Q e o G d₃ h)
    (Tx : am_mul Q e o T x x₂) (cy : am_mul Q e o c y y₂) (Rz : am_mul Q e o R z z₂)
    (gh : am_mul Q e o g h w₁) (add : IntrinsicSum Q x₂ y₂ u₁) :
    BCnGap Q e o u₁ z₂ w₁ := by
  have grp := an_group w
  obtain ⟨a,l,da,read,al⟩ := dx
  obtain ⟨⟨i,hi,di'⟩,j',a',_,dj',da',ja'⟩ := dy
  obtain ⟨b,l',db,next',bl'⟩ := dz
  obtain ⟨hh,b',db',sign'⟩ := dh
  have di := (ag_rows w one am_refl am_refl).mpr di'
  obtain ⟨j,ij⟩ := grp.reversible.toProbeSum.total i e
  have jj := grp.cancel (az_rotate w di ij rs) ((ag_rows w one am_refl am_refl).mpr dj') am_refl
  have ja := am_move w ja' (am_rev jj) (am_rev (data.2.2 d d₁ a a' hd nd one da da')) am_refl
  have ha := data.2.1 d a hd nd da
  have aj := aq_comm w ja (am_star_axis w (whole_real w ha))
  have hs := rc_succ hr rs
  have weights := bk_at_data w (blong_after w hs) hm
  obtain ⟨p,next⟩ := weights.1 d hd nd
  have az := am_move w bl' (am_rev (data.2.2 d d₂ a b hd nd two da db))
    (am_rev (weights.2.2 d d₂ p l' hd nd two next next')) am_refl
  have eq := data.2.2 d d₃ a b' hd nd three da db'
  have sign : SameRow Q a h ∨ IntrinsicSum Q h a o := by
    rcases sign' with ah|ha'
    · exact .inl (am_trans eq ah)
    exact .inr ((ag_rows w am_refl eq am_refl).mpr ha')
  obtain ⟨q,Tl,_⟩ := am_total w (ad_axis w Tx) l
  obtain ⟨v,Rp,_⟩ := am_total w (ad_axis w Rz) p
  obtain ⟨u,cj,_⟩ := am_total w (ad_axis w cy) j
  obtain ⟨k,qu⟩ := grp.reversible.toProbeSum.total q u
  have gap := bob_step w hr rs st rs' st' rr tt Nt hg price hn nN hm mM hd nd hi di ij
    read next Tl cj Rp qu
  obtain ⟨z',ak,_⟩ := am_total w (ad_axis w al) k
  have forced := grp.single (ag_distrib w qu (packet_commute w Tl al Tx)
    (packet_commute w cj aj cy) ak) add
  exact bcn_gap_scale w gap ⟨h,hh,bo_inside w,sign⟩ (am_move w ak am_refl am_refl forced)
    (packet_commute w Rp az Rz) (aq_comm w gh (cd_axis w hh))

#print axioms bob_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
