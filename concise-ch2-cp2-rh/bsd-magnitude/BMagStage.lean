import BMagFirst
import BMagLead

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

/-- Only the cutoff varies with the number of doublings. The
    inequality must hold for every clearing of that cutoff. -/
def BMagStage (Q : X → X → Prop) (e o s q c b j : X) (G : X → X → Prop) : Prop :=
  ∃ x i m, rc_count Q e o x ∧ ¬ SameRow Q x o ∧ Within Q e o b m ∧
    am_mul Q e o s x i ∧ am_mul Q e o i i m ∧
    ∀ l r u v, rc_count Q e o l → BACovers Q e o m l → am_mul Q e o s l r →
      BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u →
      BOScan Q e o (BNpPart Q e o G r) o m v → BMagLead Q e o q c j l u v

/-- The initial allowance c comes from the actual first prefix.
    It is independent of every subsequent clearing. -/
theorem bmag_start (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hq : rc_count Q e o q)
    (qs : am_mul Q e o q s g) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧
      ∀ j, SameRow Q j o → BMagStage Q e o s q c b j G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,bx⟩ := plus b e
  have hx := rc_succ hb bx
  have nx := roc_live w hb bx
  obtain ⟨i,hi,sx⟩ := cd_mul w hs hx
  obtain ⟨m,hm,ii⟩ := cd_mul w hi hi
  have xm := (bmag_bounds w hs ns hx nx sx ii).2.2
  obtain ⟨a,raw⟩ := bo_exists w data (rc_null am_refl) hm
  have ha := (biv_seen w raw (fun i z hi ni _ => pos i z hi ni)).1
  have hg := count_mul w hq hs qs
  obtain ⟨c,hc,ga⟩ := cd_mul w hg ha
  refine ⟨c,hc,?_⟩
  intro j jo
  refine ⟨x,i,m,hx,nx,within_trans w ⟨e,count_one w,bx⟩ xm,sx,ii,?_⟩
  intro l r u v hl cover sl src dst
  obtain ⟨_,right⟩ := bmag_clears w hs sl cover xm
  have hr := count_mul w hs hl sl
  have hv := (biv_seen w dst (fun _ _ _ _ _ term => bnp_count w term)).1
  have hu := (biv_seen w src (fun _ _ _ _ _ term => bnp_count w term)).1
  obtain ⟨d,hd,ra⟩ := cd_mul w hr ha
  have vd := bmag_first w data pos (bnp_part w data hr) hr
    (bmag_rule w data pos hr right) hm raw dst ra
  obtain ⟨t,_,qv⟩ := cd_mul w hq hv
  obtain ⟨z,hz,qu⟩ := cd_mul w hq hu
  obtain ⟨p,hp,qr⟩ := cd_mul w hq hr
  obtain ⟨y,_,pa⟩ := cd_mul w hp ha
  have qd := bhc_assoc w qr ra pa
  have gl := am_compose w qs sl qr
  have lc := bhc_assoc w (aq_comm w gl (cd_axis w hl)) ga pa
  obtain ⟨h,yz⟩ := plus y z
  exact ⟨o,y,t,z,t,h,am_move w am_zero_left (am_rev jo) am_refl am_refl,
    aq_comm w lc (cd_axis w hc),qv,qu,an_swap w ((rc_add_zero w am_refl).mpr am_refl),yz,
    within_trans w (be_mono w hq vd qv qd) ⟨z,hz,yz⟩⟩

#print axioms BMagStage
#print axioms bmag_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
