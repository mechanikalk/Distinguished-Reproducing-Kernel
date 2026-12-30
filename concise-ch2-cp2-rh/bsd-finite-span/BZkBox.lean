import BZkRead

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
variable {E₀ : X → Prop}

/-- Read the actual pairs on a common bounded part of the original equation. -/
def BZkBox (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (z : X) : Prop :=
  ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
    BZkRead Q e o r C (BUPoint Q e o A B) z

theorem bzk_gather (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s) :
    ∃ t, rc_count Q e o t ∧ Within Q e o r t ∧ Within Q e o s t := by
  obtain ⟨t,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  exact ⟨t,count_add w hr hs rs,⟨s,hs,rs⟩,⟨r,hr,an_swap w rs⟩⟩

theorem bzk_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (seed : C x)
    (live : BULive Q e o A B x) : BZkBox Q e o A B C x := by
  obtain ⟨y,pt⟩ := live
  obtain ⟨r,hr,ar,br,_⟩ := bce_cover w hA hB (bcu_empty (s := o) am_refl)
  obtain ⟨s,hs,xy⟩ := bce_clear w pt.1 pt.2.1
  obtain ⟨t,ht,rt,st⟩ := bzk_gather w hr hs
  exact ⟨t,ht,be_extent w rt ar,be_extent w rt br,
    fun _ base _ _ => base x y seed (bce_extend w st xy) pt⟩

theorem bzk_on (w : rw_marked Q e o f M D P) (hit : BUOn Q e o A B m b x) :
    ∃ r, rc_count Q e o r ∧ ∀ s, Within Q e o r s →
      BZkOn Q e o s (BUPoint Q e o A B) m b x := by
  obtain ⟨y,t,pt,prod,sum⟩ := hit
  obtain ⟨r,hr,xy⟩ := bce_clear w pt.1 pt.2.1
  exact ⟨r,hr,fun _ rs => ⟨y,t,bce_extend w rs xy,pt,prod,sum⟩⟩

/-- Finite recovery is closed under the full original line operation.
    Both earlier recoveries and all three signs use one common radius. -/
theorem bzk_closed (w : rw_marked Q e o f M D P) :
    BUClosed Q e o A B (BZkBox Q e o A B C) := by
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨_,_,_,_,read⟩
    exact bzk_sound w (fun _ _ _ hit => hit) read (bu_live_closed w) (fun _ _ pt => pt)
  · rintro x y ⟨r,hr,ar,br,read⟩ xy
    exact ⟨r,hr,ar,br,fun S base move line => move x y (read S base move line) xy⟩
  rintro x y z ⟨r,hr,ar,br,rx⟩ ⟨s,hs,_,_,sy⟩ ⟨m,b,u,v,hm,hb,ax,ay,az,xy,uz,mm⟩
  obtain ⟨d,hd,mb⟩ := bce_clear w hm hb
  obtain ⟨i,hi,lx⟩ := bzk_on w ax
  obtain ⟨j,hj,ly⟩ := bzk_on w ay
  obtain ⟨k,hk,lz⟩ := bzk_on w az
  obtain ⟨a,ha,ra,sa⟩ := bzk_gather w hr hs
  obtain ⟨c,hc,dc,ic⟩ := bzk_gather w hd hi
  obtain ⟨l,hl,jl,kl⟩ := bzk_gather w hj hk
  obtain ⟨n,hn,cn,ln⟩ := bzk_gather w hc hl
  obtain ⟨t,ht,at',nt⟩ := bzk_gather w ha hn
  have rt := within_trans w ra at'
  have ct := within_trans w cn nt
  have lt := within_trans w ln nt
  have stay : ∀ x y, BCeIn Q e o r x y → BUPoint Q e o A B x y → BUPoint Q e o A B x y :=
    fun _ _ _ hit => hit
  refine ⟨t,ht,be_extent w rt ar,be_extent w rt br,?_⟩
  intro S base move line
  exact line x y z m b u v (bzk_extend w rt stay rx S base move line)
    (bzk_extend (I:=BUPoint Q e o A B) w (within_trans w sa at') (fun _ _ _ hit => hit)
      sy S base move line)
    (bce_extend w (within_trans w dc ct) mb) (lx t (within_trans w ic ct))
    (ly t (within_trans w jl lt)) (lz t (within_trans w kl lt)) xy uz mm

#print axioms BZkBox
#print axioms bzk_gather
#print axioms bzk_start
#print axioms bzk_on
#print axioms bzk_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
