import BObRecover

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

/-- Agreement of the signed differences through the fixed endpoint n. -/
def BObMatch (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) (n : X) : Prop :=
  ∀ r c c₁ z z₁, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o r n →
    BObEdge Q e o G r c z → BObEdge Q e o H r c₁ z₁ → SameRow Q z z₁

/-- The cut at r = d+1 only reads coefficients through d. -/
theorem bob_cut (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (hd : rc_count Q e o d) (dr : IntrinsicSum Q d e r)
    (same : ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i d →
      G i u → H i v → SameRow Q u v)
    (rx : BObRead Q e o G r x) (ry : BObRead Q e o H r y) : SameRow Q x y := by
  have hr := rc_succ hd dr
  have nr := roc_live w hd dr
  have late := blong_after w hr
  obtain ⟨s,rs⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨N,_,rs'⟩ := cd_mul w hr (rc_succ hr rs)
  obtain ⟨m,hm,mN,first⟩ := bob_read w data hr nr rs rs' rx
  obtain ⟨l,hl,lN,second⟩ := bob_read w out hr nr rs rs' ry
  have left := bob_shorten w data hr rs rs' hm mN hd dr first
  have right := bob_shorten w out hr rs rs' hl lN hd dr second
  refine bo_prefix w am_refl ?_ left right am_refl
  rintro i j u v hi ni bound ij ⟨a,b,ia,ib,ab⟩ ⟨c,h,jc,jh,ch⟩
  obtain ⟨z,iz⟩ := out.1 i hi ni
  have ac := am_trans (same i a z hi ni bound ia iz) (out.2.2 i j z c hi ni ij iz jc)
  exact am_congr w ab ch ac (bob_spacing w late hl (rc_injective w mN lN am_refl) hi ni ij ib jh)

/-- The same initial coefficients give the same signed differences. -/
theorem bob_preserve (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (same : ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      G i u → H i v → SameRow Q u v) : BObMatch Q e o G H n := by
  rintro r c c₁ z z₁ hr nr rn
    ⟨s,t,N,R,T,x,y,a,b,rs,st,rs',Nt,rr,tt,rx,sy,Tx,Ry,az⟩ edge
  obtain ⟨d,hd,dr⟩ := (rc_cases hr).resolve_left nr
  have read := bob_read_data w out
  obtain ⟨x',rx'⟩ := read.1 r hr nr
  obtain ⟨y',sy'⟩ := read.1 s (rc_succ hr rs) (roc_live w hr rs)
  have dn := within_trans w (show Within Q e o d r from ⟨e,count_one w,dr⟩) rn
  have xx := bob_cut w data out hd dr
    (fun _ _ _ hi ni bound => same _ _ _ hi ni (within_trans w bound dn)) rx rx'
  have yy := bob_cut w data out hr rs
    (fun _ _ _ hi ni bound => same _ _ _ hi ni (within_trans w bound rn)) sy sy'
  exact (bob_unique w out hr nr
    (show BObEdge Q e o H r c z from ⟨s,t,N,R,T,x',y',a,b,rs,st,rs',Nt,rr,tt,rx',sy',
      am_move w Tx am_refl xx am_refl,am_move w Ry am_refl yy am_refl,az⟩) edge).2

#print axioms BObMatch
#print axioms bob_cut
#print axioms bob_preserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
