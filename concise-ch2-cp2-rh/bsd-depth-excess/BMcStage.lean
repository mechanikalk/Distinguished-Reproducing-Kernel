import BPzReturn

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
variable {G : X → X → Prop} {g h : X}

/-- At each scaled square, compare the same two cleared totals.
    The endpoint uses s, while the second clearing is t times the first. -/
def BMcCover (Q : X → X → Prop) (e o s t a : X) (G : X → X → Prop) : Prop :=
  ∀ x i m l r u v, rc_count Q e o x → ¬ SameRow Q x o →
    am_mul Q e o s x i → am_mul Q e o i i m → rc_count Q e o l →
    BACovers Q e o m l → am_mul Q e o t l r →
    BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u →
    BOScan Q e o (BNpPart Q e o G r) o m v →
    ∀ z, am_mul Q e o a u z → Within Q e o z v

/-- After j doublings use the original lead inequality with both
    the clearing and the unit row total multiplied by a. -/
def BMcStage (Q : X → X → Prop) (e o s t a q c b j : X) (G : X → X → Prop) : Prop :=
  ∃ x i m, rc_count Q e o x ∧ ¬ SameRow Q x o ∧ Within Q e o b m ∧
    am_mul Q e o s x i ∧ am_mul Q e o i i m ∧
    ∀ l r u v l' u', rc_count Q e o l → BACovers Q e o m l → am_mul Q e o t l r →
      BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u →
      BOScan Q e o (BNpPart Q e o G r) o m v →
      am_mul Q e o a l l' → am_mul Q e o a u u' → BMagLead Q e o q c j l' u' v

/-- A fixed allowance from the first raw prefix suffices for all
    subsequent choices of clearing, since l ≤ a l. -/
theorem bmc_start (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ht : rc_count Q e o t) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hq : rc_count Q e o q) (qt : am_mul Q e o q t g) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧
      ∀ j, SameRow Q j o → BMcStage Q e o s t a q c b j G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,bx⟩ := plus b e
  have hx := rc_succ hb bx
  have nx := roc_live w hb bx
  obtain ⟨i,hi,sx⟩ := cd_mul w hs hx
  obtain ⟨m,hm,ii⟩ := cd_mul w hi hi
  have xm := (bmag_bounds w hs ns hx nx sx ii).2.2
  obtain ⟨z,raw⟩ := bo_exists w data (rc_null am_refl) hm
  have hz := (biv_seen w raw (fun i u hi ni _ => pos i u hi ni)).1
  obtain ⟨c,hc,gz⟩ := cd_mul w (count_mul w hq ht qt) hz
  refine ⟨c,hc,?_⟩
  intro j jo
  refine ⟨x,i,m,hx,nx,within_trans w ⟨e,count_one w,bx⟩ xm,sx,ii,?_⟩
  intro l r u v l' u' hl cover tl src dst al au
  have right := (bmag_clears w ht tl cover xm).2
  have hr := count_mul w ht hl tl
  have hv := (biv_seen w dst (fun _ _ _ _ _ term => bnp_count w term)).1
  have hu := (biv_seen w src (fun _ _ _ _ _ term => bnp_count w term)).1
  obtain ⟨d,_,rz⟩ := cd_mul w hr hz
  have vd := bmag_first w data pos (bnp_part w data hr) hr
    (bmag_rule w data pos hr right) hm raw dst rz
  obtain ⟨k,_,qv⟩ := cd_mul w hq hv
  obtain ⟨n,hn,qu⟩ := cd_mul w hq (count_mul w ha hu au)
  obtain ⟨p,hp,qr⟩ := cd_mul w hq hr
  obtain ⟨y,_,pz⟩ := cd_mul w hp hz
  have qd := bhc_assoc w qr rz pz
  have gl := am_compose w qt tl qr
  have lc := bhc_assoc w (aq_comm w gl (cd_axis w hl)) gz pz
  obtain ⟨y',_,cl⟩ := cd_mul w hc (count_mul w ha hl al)
  have ll := be_mono w hl (be_pos w ha na) (am_one_right w (cd_axis w hl))
    (aq_comm w al (cd_axis w hl))
  have yy := be_mono w hc ll (aq_comm w lc (cd_axis w hc)) cl
  obtain ⟨h,yn⟩ := plus y' n
  exact ⟨o,y',k,n,k,h,am_move w am_zero_left (am_rev jo) am_refl am_refl,
    cl,qv,qu,an_swap w ((rc_add_zero w am_refl).mpr am_refl),yn,
    within_trans w (be_mono w hq vd qv qd) (within_trans w yy ⟨n,hn,yn⟩)⟩

#print axioms BMcCover
#print axioms BMcStage
#print axioms bmc_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
