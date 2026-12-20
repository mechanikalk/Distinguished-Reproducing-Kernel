import OPOrbitAverage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Appending one digit below l to a count below b gives a count
    below l times b. Division by l reads back both parts. -/
theorem op_word_append (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (lb : am_mul Q e o l b y)
    (hc : rc_count Q e o c) (cb : Smaller Q e o c b)
    (hd : rc_count Q e o d) (dl : Smaller Q e o d l) :
    ∃ p, rc_count Q e o p ∧ Smaller Q e o p y ∧ CountDivision Q e o l p c d := by
  obtain ⟨g,hg,ng,cg⟩ := cb
  obtain ⟨s,hs,se⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨a,ha,lc⟩ := cd_mul w hl hc
  obtain ⟨t,ht,ls⟩ := cd_mul w hl hs
  obtain ⟨u,hu,lg⟩ := cd_mul w hl hg
  have tl := ag_distrib w se ls (am_one_right w (cd_axis w hl)) lg
  have du := (op_bound w hu hd).resolve_left (fun ud =>
    read_no_back w dl (within_trans w ⟨t,ht,an_swap w tl⟩ ud))
  obtain ⟨r,hr,nr,dr⟩ := du
  obtain ⟨p,ad⟩ := (an_group w).reversible.toProbeSum.total a d
  exact ⟨p,count_add w ha hd ad,⟨r,hr,nr,bezout_translate w dr ad (ag_distrib w cg lc lg lb)⟩,
    hc,hd,dl,a,lc,ad⟩

/-- At each length there exists a relation from inputs to codes.
    Agreement of two codes recovers matching digits at every index.
    An input may have more than one code. -/
theorem op_word_code (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (pow : rpow_at Q e o l a b)
    (F : X → X → X → Prop)
    (all : ∀ t i, rc_count Q e o t → Smaller Q e o t z → rc_count Q e o i →
      ∃ d, rc_count Q e o d ∧ Smaller Q e o d l ∧ F t i d)
    (move : ∀ t i j d, SameRow Q i j → F t i d → F t j d) :
    ∃ G : X → X → Prop,
      (∀ t, rc_count Q e o t → Smaller Q e o t z →
        ∃ c, rc_count Q e o c ∧ Smaller Q e o c b ∧ G t c) ∧
      ∀ t u c p, G t c → G u p → SameRow Q c p →
        ∀ i, rc_count Q e o i → Smaller Q e o i a →
          ∃ d h, F t i d ∧ F u i h ∧ SameRow Q d h := by
  refine rpow_induct pow (fun k x => ∃ G : X → X → Prop,
    (∀ t, rc_count Q e o t → Smaller Q e o t z →
      ∃ c, rc_count Q e o c ∧ Smaller Q e o c x ∧ G t c) ∧
    ∀ t u c p, G t c → G u p → SameRow Q c p →
      ∀ i, rc_count Q e o i → Smaller Q e o i k →
        ∃ d h, F t i d ∧ F u i h ∧ SameRow Q d h) ?_ ?_
  · intro k x ko xe
    refine ⟨fun _ c => SameRow Q c o,?_,?_⟩
    · intro t _ _
      have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      exact ⟨o,rc_null am_refl,⟨e,count_one w,am_one_live w,
        (ag_rows w am_refl am_refl xe).mpr oe⟩,am_refl⟩
    rintro t u c p _ _ _ i hi ⟨v,hv,nv,iv⟩
    exact (nv (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl ko).mp iv)).2).elim
  rintro k j x y lk ⟨G,old,decode⟩ kj lx
  refine ⟨fun t p => ∃ c d, G t c ∧ F t k d ∧ CountDivision Q e o l p c d,?_,?_⟩
  · intro t ht tz
    obtain ⟨c,hc,cx,gc⟩ := old t ht tz
    obtain ⟨d,hd,dl,fd⟩ := all t k ht tz (rpow_count lk)
    obtain ⟨p,hp,py,read⟩ := op_word_append w hl lx hc cx hd dl
    exact ⟨p,hp,py,c,d,gc,fd,read⟩
  rintro t u p v ⟨c,d,gc,fd,hc,hd,dl,r,lc,rd⟩ ⟨q,h,gq,fh,second⟩ pv i hi ij
  have first : CountDivision Q e o l v c d :=
    ⟨hc,hd,dl,r,lc,(ag_rows w am_refl am_refl pv).mp rd⟩
  obtain ⟨cq,dh⟩ := residue_unique w hl first second
  rcases op_box_last w kj ij with ik|ik
  · exact decode t u c q gc gq cq i hi ik
  exact ⟨d,h,move t k i d (am_rev ik) fd,move u k i h (am_rev ik) fh,dh⟩

/-- More inputs than possible codes force two distinct input rows
    to have matching digits throughout the word. -/
theorem op_word_match (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (_nl : ¬ SameRow Q l o) (pow : rpow_at Q e o l a b)
    (hz : rc_count Q e o z) (bz : Smaller Q e o b z)
    (F : X → X → X → Prop)
    (all : ∀ t i, rc_count Q e o t → Smaller Q e o t z → rc_count Q e o i →
      ∃ d, rc_count Q e o d ∧ Smaller Q e o d l ∧ F t i d)
    (move : ∀ t i j d, SameRow Q i j → F t i d → F t j d) :
    ∃ t u, rc_count Q e o t ∧ Smaller Q e o t z ∧ rc_count Q e o u ∧
      Smaller Q e o u z ∧ (¬ SameRow Q t u) ∧
      ∀ i, rc_count Q e o i → Smaller Q e o i a →
        ∃ d h, F t i d ∧ F u i h ∧ SameRow Q d h := by
  obtain ⟨G,codes,decode⟩ := op_word_code w hl pow F all move
  obtain ⟨t,u,c,p,ht,tz,hu,uz,ne,gc,gp,cp⟩ :=
    op_box_collision w hz (op_period_power_count w hl pow) bz G codes
  exact ⟨t,u,ht,tz,hu,uz,ne,decode t u c p gc gp cp⟩

#print axioms op_word_append
#print axioms op_word_code
#print axioms op_word_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
