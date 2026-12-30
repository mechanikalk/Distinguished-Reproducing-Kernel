import BCvLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u : X}

/-- Restrict the original hits to labels strictly below the current bound.
    The equivalence is needed only at indices visited by the scan. -/
def BCvPrefix (Q : X → X → Prop) (e o u m : X)
    (C : X → Prop) (R : X → X → Prop) (V : X → Prop) : Prop :=
  ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
    (V i ↔ C i ∧ ∃ t, rc_count Q e o t ∧ Smaller Q e o t u ∧ R i t)

theorem bcv_tally_full {C : X → Prop} {R : X → X → Prop}
    (labels : BCvLabel Q e o p m C R) : BCvPrefix Q e o p m C R C := by
  intro i hi ni im
  exact ⟨fun hit => ⟨hit,(labels i ⟨hi,ni,im,hit⟩).1⟩,fun hit => hit.1⟩

theorem bcv_tally_empty (w : rw_marked Q e o f M D P) {C V : X → Prop} {R : X → X → Prop}
    (uo : SameRow Q u o) (pre : BCvPrefix Q e o u m C R V)
    (read : CountRead Q e o V m a i) : SameRow Q a o := by
  refine bqp_empty w read ?_
  rintro j ⟨hj,nj,jm,hit⟩
  obtain ⟨_,t,ht,⟨v,hv,nv,tv⟩,_⟩ := (pre j hj nj jm).mp hit
  exact nv (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w hv)
    ((ag_rows w am_refl am_refl uo).mp tv)).2

/-- Remove the last label from the scan. Uniqueness makes the remaining
    test precisely the preceding prefix, even for different row names. -/
theorem bcv_tally_split (w : rw_marked Q e o f M D P) {C V : X → Prop} {R : X → X → Prop}
    (labels : BCvLabel Q e o p m C R) (ht : rc_count Q e o t) (tu : IntrinsicSum Q t e u)
    (pre : BCvPrefix Q e o u m C R V) (read : CountRead Q e o V m a i) :
    ∃ W Y : X → Prop, ∃ b c j k, BCvPrefix Q e o t m C R W ∧
      (∀ h, rc_count Q e o h → ¬ SameRow Q h o → Within Q e o h m → (Y h ↔ C h ∧ R h t)) ∧
      CountRead Q e o W m b j ∧ CountRead Q e o Y m c k ∧ IntrinsicSum Q b c a := by
  have test : ∀ h, BQSeen Q e o V m h → R h t ∨ ¬ R h t := by
    rintro h ⟨hh,nh,hm,hit⟩
    obtain ⟨ch,r,_,_,hr⟩ := (pre h hh nh hm).mp hit
    have law := labels h ⟨hh,nh,hm,ch⟩
    rcases hs_row_cases w r t with rt|nt
    · exact .inl (law.2.2 r t hr rt)
    exact .inr (fun ht' => nt (law.2.1 r t hr ht'))
  obtain ⟨c,k,b,j,last,old,cb⟩ := bqp_partition (U:=fun h => R h t) w test read
  refine ⟨_,_,b,c,j,k,?_,?_,old,last,an_swap w cb⟩
  · intro h hh nh hm
    constructor
    · rintro ⟨hit,miss⟩
      obtain ⟨ch,r,hr,⟨d,hd,nd,rd⟩,label⟩ := (pre h hh nh hm).mp hit
      obtain ⟨v,hv,vd⟩ := (rc_cases hd).resolve_left nd
      obtain ⟨z,rv⟩ := (an_group w).reversible.toProbeSum.total r v
      have zt := rc_injective w (defect_assoc w rv vd rd) tu am_refl
      have rt := (ag_rows w am_refl am_refl zt).mp rv
      exact ⟨ch,r,hr,⟨v,hv,fun vo => miss ((labels h ⟨hh,nh,hm,ch⟩).2.2 r t label
        ((rc_add_zero w vo).mp rt)),rt⟩,label⟩
    rintro ⟨ch,r,hr,⟨v,hv,nv,rv⟩,label⟩
    refine ⟨(pre h hh nh hm).mpr ⟨ch,r,hr,bh_up w ⟨v,hv,nv,rv⟩ ⟨e,count_one w,tu⟩,label⟩,?_⟩
    intro last'
    have rt := (labels h ⟨hh,nh,hm,ch⟩).2.1 r t label last'
    exact nv ((an_group w).cancel rv ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).2
      (am_rev rt))
  intro h hh nh hm
  exact ⟨fun hit => ⟨((pre h hh nh hm).mp hit.1).1,hit.2⟩,
    fun hit => ⟨(pre h hh nh hm).mpr ⟨hit.1,t,ht,⟨e,count_one w,am_one_live w,tu⟩,hit.2⟩,hit.2⟩⟩

/-- Add the four scans label by label, using the same label in all
    of them and advancing the common count exactly once per label. -/
theorem bcv_tally (w : rw_marked Q e o f M D P) {J : X → X → X → X → X → Prop}
    {C D' E' H' : X → Prop} {R S T U : X → X → Prop} (hp : rc_count Q e o p)
    (lc : BCvLabel Q e o p m C R) (ld : BCvLabel Q e o p n D' S)
    (le : BCvLabel Q e o p l E' T) (lh : BCvLabel Q e o p r H' U)
    (zero : ∀ a b c d k, SameRow Q a o → SameRow Q b o → SameRow Q c o → SameRow Q d o →
      SameRow Q k o → J a b c d k)
    (add : ∀ a b c d i x y z t j A B E F k, J a b c d i → J x y z t j →
      IntrinsicSum Q a x A → IntrinsicSum Q b y B → IntrinsicSum Q c z E →
      IntrinsicSum Q d t F → IntrinsicSum Q i j k → J A B E F k)
    (each : ∀ t, rc_count Q e o t → Smaller Q e o t p → ∀ V W Y Z : X → Prop,
      (∀ a, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a m → (V a ↔ C a ∧ R a t)) →
      (∀ a, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a n → (W a ↔ D' a ∧ S a t)) →
      (∀ a, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a l → (Y a ↔ E' a ∧ T a t)) →
      (∀ a, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a r → (Z a ↔ H' a ∧ U a t)) →
      ∀ a b c d i j k q, CountRead Q e o V m a i → CountRead Q e o W n b j →
        CountRead Q e o Y l c k → CountRead Q e o Z r d q → J a b c d e)
    (ra : CountRead Q e o C m a i) (rb : CountRead Q e o D' n b j)
    (rc : CountRead Q e o E' l c k) (rd : CountRead Q e o H' r d q) : J a b c d p := by
  refine rc_induct hp (fun u => Within Q e o u p → ∀ V W Y Z : X → Prop,
    BCvPrefix Q e o u m C R V → BCvPrefix Q e o u n D' S W →
    BCvPrefix Q e o u l E' T Y → BCvPrefix Q e o u r H' U Z →
    ∀ a b c d i j k q, CountRead Q e o V m a i → CountRead Q e o W n b j →
      CountRead Q e o Y l c k → CountRead Q e o Z r d q → J a b c d u)
    ?_ ?_ (bo_inside w) C D' E' H' (bcv_tally_full lc) (bcv_tally_full ld)
    (bcv_tally_full le) (bcv_tally_full lh) a b c d i j k q ra rb rc rd
  · intro u uo _ V W Y Z hv hw hy hz a b c d i j k q va wb yc zd
    exact zero a b c d u (bcv_tally_empty w uo hv va) (bcv_tally_empty w uo hw wb)
      (bcv_tally_empty w uo hy yc) (bcv_tally_empty w uo hz zd) uo
  intro t u ht prev tu up V W Y Z hv hw hy hz a b c d i j k q va wb yc zd
  obtain ⟨V₁,V₂,a₁,a₂,_,_,pv,ev,rv,sv,av⟩ := bcv_tally_split w lc ht tu hv va
  obtain ⟨W₁,W₂,b₁,b₂,_,_,pw,ew,rw,sw,bw⟩ := bcv_tally_split w ld ht tu hw wb
  obtain ⟨Y₁,Y₂,c₁,c₂,_,_,py,ey,ry,sy,cy⟩ := bcv_tally_split w le ht tu hy yc
  obtain ⟨Z₁,Z₂,d₁,d₂,_,_,pz,ez,rz,sz,dz⟩ := bcv_tally_split w lh ht tu hz zd
  have old := prev (within_trans w ⟨e,count_one w,tu⟩ up) V₁ W₁ Y₁ Z₁ pv pw py pz
    a₁ b₁ c₁ d₁ _ _ _ _ rv rw ry rz
  have last := each t ht (bh_up w ⟨e,count_one w,am_one_live w,tu⟩ up)
    V₂ W₂ Y₂ Z₂ ev ew ey ez a₂ b₂ c₂ d₂ _ _ _ _ sv sw sy sz
  exact add a₁ b₁ c₁ d₁ t a₂ b₂ c₂ d₂ e a b c d u old last av bw cy dz tu

#print axioms BCvPrefix
#print axioms bcv_tally_full
#print axioms bcv_tally_empty
#print axioms bcv_tally_split
#print axioms bcv_tally
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
