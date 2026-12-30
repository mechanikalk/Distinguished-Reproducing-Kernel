import BYsModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c d i k l n p s t u v x y : X}
variable {G W : X → X → Prop}

/-- A weight is blank away from eligible primes. At a prime p it can
    spend at most d copies of p. -/
def BYtWeight (Q : X → X → Prop) (e o t d : X) (W : X → X → Prop) : Prop :=
  ∀ p v, rc_count Q e o p → ¬ SameRow Q p o → W p v → rc_count Q e o v ∧
    ((BPgPrime Q e o t p ∧ ∃ b, am_mul Q e o d p b ∧ Within Q e o v b) ∨ SameRow Q v o)

theorem byt_term_pos (w : rw_marked Q e o f M D P)
    (pos : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → G a b → rc_count Q e o b)
    (out : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → W a b → rc_count Q e o b)
    (nn : ¬ SameRow Q n o) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (term : BLTerm Q e o G W p n y) : rc_count Q e o y := by
  obtain ⟨a,b,pa,pb,ab⟩ := term
  refine count_mul w (out p a hp np pa) ?_ ab
  rcases pb with ⟨m,hm,pm,mb⟩|⟨_,bo⟩
  · exact pos m b hm (fun mo => nn ((am_zero w pm).mpr (.inr mo))) mb
  exact rc_null bo

/-- Deleting a prime removes at most one incidence. Thus either the
    full incidence count or the unit may be used in both copies of
    the cofactor bound. -/
theorem byt_term (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hd : rc_count Q e o d) (hk : rc_count Q e o k)
    (pos : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → G a b → rc_count Q e o b)
    (weight : BYtWeight Q e o t d W)
    (save : ∀ a x y j u v b, rc_count Q e o a → ¬ SameRow Q a o →
      BODiv Q e o (BPgUnit Q e o t) a x → G a y → IntrinsicSum Q x e j →
      am_mul Q e o j y u → am_mul Q e o j u v → am_mul Q e o k a b → Within Q e o v b)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (freq : BODiv Q e o (BPgUnit Q e o t) n x)
    (kn : am_mul Q e o k n b) (db : am_mul Q e o d b l)
    (hs : rc_count Q e o s) (choice : SameRow Q s x ∨ SameRow Q s e)
    (ss : am_mul Q e o s s c)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (term : BLTerm Q e o G W p n y)
    (mark : BLTerm Q e o (BAOnes Q e) (BPgUnit Q e o t) p n i)
    (cy : am_mul Q e o c y u) (li : am_mul Q e o l i v) : Within Q e o u v := by
  have hl := count_mul w hd (count_mul w hk hn kn) db
  have hi := byt_term_pos w (G:=BAOnes Q e)
    (fun _ _ _ _ hit => count_move w (count_one w) (am_rev hit)) (bpg_pos w) nn hp np mark
  have zero : SameRow Q y o → Within Q e o u v := fun yo =>
    ⟨v,count_mul w hl hi li,an_swap w ((rc_add_zero w ((am_zero w cy).mpr (.inr yo))).mpr am_refl)⟩
  obtain ⟨r,z,pr,pz,rz⟩ := term
  obtain ⟨hr,allowed⟩ := weight p r hp np pr
  rcases allowed with ⟨prime,h,dp,rh⟩|ro
  · rcases pz with ⟨a,ha,pa,az⟩|⟨_,zo⟩
    · have na := fun ao => nn ((am_zero w pa).mpr (.inr ao))
      have hz := pos a z ha na az
      obtain ⟨g,prev⟩ := (bo_repeat_data w (bpg_unit w ht)).1 a ha na
      have hg := bsz_div_scan (G:=BPgUnit Q e o t) w (bpg_pos w) prev
      obtain ⟨j,gj⟩ := (an_group w).reversible.toProbeSum.total g e
      have hj := rc_succ hg gj
      have sj : Within Q e o s j := by
        rcases choice with sx|se
        · obtain ⟨gain,flat⟩ := bpf_hit w ht prime.1 ha na pa prev freq
          rcases cd_decide w hp ha with yes|no
          · exact ⟨e,count_one w,(ag_rows w (am_trans (flat (.inr yes)) (am_rev sx))
              am_refl am_refl).mp gj⟩
          exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
            (am_trans sx ((an_group w).single (gain prime.2 no) gj))⟩
        exact ⟨g,hg,(ag_rows w (am_rev se) am_refl am_refl).mp (an_swap w gj)⟩
      obtain ⟨J,_,jj⟩ := cd_mul w hj hj
      obtain ⟨Z,hZ,cz⟩ := cd_mul w (count_mul w hs hs ss) hz
      obtain ⟨A,hA,jz⟩ := cd_mul w hj hz
      obtain ⟨B,_,jA⟩ := cd_mul w hj hA
      obtain ⟨K,_,ka⟩ := cd_mul w hk ha
      have small := be_mono w hz (be_both w hs hj sj ss jj)
        (aq_comm w cz (cd_axis w hz)) (aq_comm w (am_compose w jj jz jA) (cd_axis w hz))
      have bound := within_trans w small (save a g z j A B K ha na prev az gj jz jA ka)
      obtain ⟨m,q,pm,pq,mq⟩ := mark
      have me := (pm.resolve_right (fun no => no.1 prime)).2
      obtain ⟨_,_,_,qe⟩ := pq.resolve_right (fun no => no.1 ⟨a,ha,pa⟩)
      have ie := am_congr w mq am_one_left me qe
      have lv := am_congr w (am_one_right w (cd_axis w hl)) li am_refl (am_rev ie)
      exact bk_upper w (bq_box_mul w ⟨r,hr,rh,.inl am_refl⟩ ⟨Z,hZ,bound,.inl am_refl⟩
        (packet_commute w cz rz cy)
        (am_move w (am_compose w dp (packet_commute w ka pa kn) db) am_refl am_refl lv))
    exact zero ((am_zero w rz).mpr (.inr zo))
  exact zero ((am_zero w rz).mpr (.inl ro))

/-- Sum over the very same eligible prime divisors. Using the unit
    when the count is blank keeps the cancelling factor positive and
    forces the weighted sum itself to be blank in that case. -/
theorem byt_collect (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hd : rc_count Q e o d) (hk : rc_count Q e o k)
    (pos : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → G a b → rc_count Q e o b)
    (weight : BYtWeight Q e o t d W)
    (save : ∀ a x y j u v b, rc_count Q e o a → ¬ SameRow Q a o →
      BODiv Q e o (BPgUnit Q e o t) a x → G a y → IntrinsicSum Q x e j →
      am_mul Q e o j y u → am_mul Q e o j u v → am_mul Q e o k a b → Within Q e o v b)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (freq : BODiv Q e o (BPgUnit Q e o t) n x) (read : BBFold Q e o G W n y)
    (kn : am_mul Q e o k n b) (db : am_mul Q e o d b l) (xy : am_mul Q e o x y u) :
    rc_count Q e o y ∧ Within Q e o y l ∧ Within Q e o u l := by
  have hx := bsz_div_scan (G:=BPgUnit Q e o t) w (bpg_pos w) freq
  have hy := bsz_div_scan (G:=fun p v => BLTerm Q e o G W p n v) w
    (fun _ _ hp np => byt_term_pos w pos
      (fun p v hp np hit => (weight p v hp np hit).1) nn hp np) read
  have hl := count_mul w hd (count_mul w hk hn kn) db
  obtain ⟨s,hs,ns,xs,choice⟩ : ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      Within Q e o x s ∧ (SameRow Q s x ∨ SameRow Q s e) := by
    rcases hs_row_cases w x o with xo|nx
    · exact ⟨e,count_one w,am_one_live w,
        ⟨e,count_one w,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩,.inr am_refl⟩
    exact ⟨x,hx,nx,bo_inside w,.inl am_refl⟩
  obtain ⟨c,hc,ss⟩ := cd_mul w hs hs
  have unit := bpg_unit w ht
  have row := bl_cols w (ba_ones w) unit hn nn
  obtain ⟨i,scan⟩ := bo_exists w row (rc_null am_refl) hn
  have ix := ba_fold_column w unit hn nn (bo_inside w) scan freq
  obtain ⟨a,cy,left⟩ := bmd_slice_scan w hc read
  obtain ⟨v,li,right⟩ := bmd_slice_scan w hl scan
  have av : Within Q e o a v := by
    refine bpf_allow w (bmd_slice_data w row hl) (rc_null am_refl) ?_ left right
      am_zero_left (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
    rintro p _ _ _ hp np _ ⟨_,term,prod⟩ ⟨_,mark,mul⟩ add
    exact byt_term w ht hd hk pos weight save hn nn freq kn db hs choice ss hp np term mark prod
      (am_move w mul am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w add)))
  obtain ⟨z,_,ls⟩ := cd_mul w hl hs
  have az := within_trans w av (be_mono w hl xs (am_move w li am_refl ix am_refl) ls)
  obtain ⟨r,hr,sy⟩ := cd_mul w hs hy
  have rl := be_order w hs ns hr hl (bhc_assoc w ss sy cy) (aq_comm w ls (cd_axis w hs)) az
  have ys := aq_comm w sy (cd_axis w hy)
  exact ⟨hy,within_trans w (be_mono w hy (be_pos w hs ns) (am_one_right w (cd_axis w hy)) ys) rl,
    within_trans w (be_mono w hy xs (aq_comm w xy (cd_axis w hy)) ys) rl⟩

#print axioms BYtWeight
#print axioms byt_term_pos
#print axioms byt_term
#print axioms byt_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
