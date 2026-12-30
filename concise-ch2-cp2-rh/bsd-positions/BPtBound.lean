import BPtScale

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

/-- At a fading layer every pair passes, however small or large
    the separation. The cutoff comes before the grid and the marks. -/
theorem bpt_all (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H) (thin : BOThin Q e o H)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ A B h F G c p a n d v x y s,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      BPtGap Q e o A B h F G c p a n d → BKAt Q e o H n p v →
      am_mul Q e o d v x → am_mul Q e o k x y → am_mul Q e o n n s → Box Q e o y s := by
  obtain ⟨b,hb,late⟩ := bor_forward w data small thin k hk nk
  refine ⟨b,hb,?_⟩
  intro A B h F G c p a n d v x y s hc nc bc gap obs dv kx nn
  obtain ⟨l,cc⟩ := (an_group w).reversible.toProbeSum.total c c
  have dp : Within Q e o d p := ⟨l,count_add w hc hc cc,an_swap w (bpt_exact w gap cc)⟩
  obtain ⟨hd,_,_,_,_,_,_,_,_,_,_,left,_⟩ := gap
  obtain ⟨hp,_,hn,div,_⟩ := left
  obtain ⟨r,pv,_⟩ := am_total w (cd_axis w hp.1) v
  obtain ⟨u,kr,_⟩ := am_total w (cd_axis w hk) r
  obtain ⟨j,kv,_⟩ := am_total w (cd_axis w hk) v
  have hv := (bk_at_data w data hn).2.1 p v hp.1 hp.2.1 obs
  exact bpt_scale w hd hp.1 hp.2.1 dp (whole_mul w (.inl hk) hv kv)
    (count_mul w hn hn nn) (packet_commute w kv dv kx) (packet_commute w kv pv kr)
    (late c p a n v r u s hc nc bc hp.1 hp.2.1 hn div obs pv kr nn)

/-- Conversely one pair per late ordinate suffices when a fixed
    multiple of its separation covers the prime. -/
theorem bpt_one (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (small : BCrSmall Q e o H)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (hit : ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → ∃ p a n d l v x y s,
          BPtGap Q e o A B h F G c p a n d ∧ am_mul Q e o j d l ∧ Within Q e o p l ∧
          BKAt Q e o H n p v ∧ am_mul Q e o d v x ∧ am_mul Q e o k x y ∧
          am_mul Q e o n n s ∧ Box Q e o y s) : BOThin Q e o H := by
  apply bor_backward (A:=A) (B:=B) (F:=F) (G:=G) (h:=h) w data small
  intro k hk nk
  obtain ⟨i,hi,kj⟩ := cd_mul w hk hj
  obtain ⟨b,hb,late⟩ := hit i hi (aq_live w kj nk nj)
  refine ⟨b,hb,?_⟩
  intro c hc nc bc
  obtain ⟨p,a,n,d,l,v,x,y,s,gap,jd,pl,obs,dv,ix,nn,box⟩ := late c hc nc bc
  obtain ⟨hd,_,_,_,_,_,_,_,_,_,_,left,_⟩ := gap
  obtain ⟨hp,_,hn,_⟩ := id left
  obtain ⟨r,pv,_⟩ := am_total w (cd_axis w hp.1) v
  obtain ⟨u,kr,_⟩ := am_total w (cd_axis w hk) r
  obtain ⟨t,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨q,jx,_⟩ := am_total w (cd_axis w hj) x
  have lv := am_compose w jd dv jx
  have hv := (bk_at_data w data hn).2.1 p v hp.1 hp.2.1 obs
  have hl := count_mul w hj hd jd
  have nl : ¬ SameRow Q l o := by
    intro lo
    obtain ⟨g,hg,pg⟩ := pl
    exact hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl lo).mp pg)).1
  exact ⟨p,a,n,v,r,u,s,left,obs,pv,kr,nn,
    bpt_scale w hp.1 hl nl pl (whole_mul w (.inl hk) hv kv) (count_mul w hn hn nn)
      (packet_commute w kv pv kr) (packet_commute w kv lv (bhc_assoc w kj jx ix)) box⟩

#print axioms bpt_all
#print axioms bpt_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
