import BObRead
import BObRamp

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

/-- At the first cut, shortening the transposed scan leaves no terms. -/
theorem bob_origin (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ro : SameRow Q r o) (rs : IntrinsicSum Q r e s)
    (read : BObRead Q e o G s z) : SameRow Q z o := by
  have hr : rc_count Q e o r := rc_null ro
  have hs := rc_succ hr rs
  obtain ⟨t,st⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨N,_,sT⟩ := cd_mul w hs (rc_succ hs st)
  obtain ⟨m,hm,mN,tail⟩ := bob_read w data hs (roc_live w hr rs) st sT read
  rcases bo_cases (bob_shorten w data hs st sT hm mN hr rs tail) with
    ⟨_,zo⟩|⟨a,_,ha,_,ar,_⟩
  · exact zo
  exact (roc_live w ha ar ro).elim

/-- Differences through a given bound determine the readings through
    its successor. The first cut supplies the initial value, and each
    next step cancels the positive square of the preceding index. -/
theorem bob_prefix (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H) {D' : X}
    (_hd : rc_count Q e o D')
    (same : ∀ r c c₁ z z₁, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o r D' →
      BObEdge Q e o G r c z → BObEdge Q e o H r c₁ z₁ → SameRow Q z z₁)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (dr : ∃ d, rc_count Q e o d ∧ IntrinsicSum Q d e r ∧ Within Q e o d D') :
    ∀ x y, BObRead Q e o G r x → BObRead Q e o H r y → SameRow Q x y := by
  obtain ⟨d,hd,step,bound⟩ := dr
  refine rc_induct hd (fun j => Within Q e o j D' →
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o → IntrinsicSum Q j e k →
    ∀ x y, BObRead Q e o G k x → BObRead Q e o H k y → SameRow Q x y)
    ?_ ?_ bound r hr nr step
  · intro j jo _ s _ _ js x y left right
    exact am_trans (bob_origin w data jo js left) (am_rev (bob_origin w out jo js right))
  intro j i hj ih ji below k hk nk ik x y left right
  have hi := rc_succ hj ji
  have ni := roc_live w hj ji
  obtain ⟨c,z,edge⟩ := bob_supply w data hi ni
  obtain ⟨c₁,z₁,other⟩ := bob_supply w out hi ni
  have zz := same i c c₁ z z₁ hi ni below edge other
  obtain ⟨s,t,N,R,T,p,q,a,b,is',st,_,_,ii,tt,ip,sq,Tp,Rq,az⟩ := edge
  obtain ⟨s',t',N',R',T',p',q',a',b',is'',st',_,_,ii',tt',ip',sq',Tp',Rq',az'⟩ := other
  have grp := an_group w
  have ss := grp.single is' is''
  have ts := grp.single ((ag_rows w ss am_refl am_refl).mp st) st'
  have pp := ih (within_trans w ⟨e,count_one w,ji⟩ below) i hi ni ji p p' ip ip'
  have aa := am_congr w Tp Tp' (am_congr w tt tt' ts ts) pp
  have bb := grp.single ((ag_rows w aa zz am_refl).mp az) az'
  have RR := am_congr w ii ii' am_refl am_refl
  have qq := (am_cancel w (aq_live w ii ni ni) Rq
    (am_move w Rq' (am_rev RR) am_refl am_refl)).mpr bb
  have xq := (bob_read_data w data).2.2 k s x q hk nk (grp.single ik is') left sq
  have yq := (bob_read_data w out).2.2 k s' y q' hk nk (grp.single ik is'') right sq'
  exact am_trans xq (am_trans qq (am_rev yq))

#print axioms bob_origin
#print axioms bob_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
