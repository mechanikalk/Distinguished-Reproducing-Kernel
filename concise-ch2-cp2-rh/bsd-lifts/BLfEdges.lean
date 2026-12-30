import BLfHead
import BLfTail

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

/-- Use the very same quotient, remainder and reading at both cuts.
    The two end contributions satisfy the full weighted estimate.
    The intervening signed contribution is the difference of the cuts. -/
theorem blf_edges (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (shift : BWnShift Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ p n q a z l d v,
        rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
        CountDivision Q e o p n q a → rc_count Q e o z → rc_count Q e o l →
        ¬ SameRow Q l o → Within Q e o b l → IntrinsicSum Q z l q →
        am_mul Q e o l l d → Within Q e o d q → BKAt Q e o G n p v →
        ∃ s t L R E M K W I J N, rc_count Q e o s ∧ IntrinsicSum Q a e t ∧
          IntrinsicSum Q s t p ∧ BLfPart Q e o G p s l z L ∧ BLfPart Q e o G p s z l R ∧
          IntrinsicSum Q L M R ∧ IntrinsicSum Q R E v ∧
          am_mul Q e o k L K ∧ am_mul Q e o p K W ∧
          am_mul Q e o k E I ∧ am_mul Q e o p I J ∧ am_mul Q e o n n N ∧
          Box Q e o W N ∧ Box Q e o J N := by
  intro k hk nk
  obtain ⟨c,hc,head⟩ := blf_head w data shift k hk nk
  obtain ⟨d,hd,tail⟩ := blf_tail w data shift k hk nk
  obtain ⟨b,hb,both⟩ := bb_middle_after w hc hd
  refine ⟨b,hb,?_⟩
  intro p n q a z l f v hp np hn div hz hl nl bl zl ll dq obs
  obtain ⟨cl,dl,_⟩ := both l bl
  obtain ⟨s,t,x,y,h,u,r,j,m,E,I,J,N,hs,ae,st,left,base,lx,yh,pu,sx,vj,rE,kE,pI,nn,bE⟩ :=
    tail p n q a z l f v hp np hn div hz hl nl dl zl ll dq obs
  obtain ⟨L,K,W,hL,kL,pK,bL⟩ :=
    head p n q a z l f s N hp hn div hz hl cl zl ll dq hs ⟨t,rc_succ div.2.1 ae,st⟩ nn
  have grp := an_group w
  obtain ⟨R,jR⟩ := grp.reversible.onto j r
  obtain ⟨M,LM⟩ := grp.reversible.onto L R
  obtain ⟨V,RE⟩ := grp.reversible.toProbeSum.total R E
  have same := grp.cancel (az_rotate w jR RE rE) (an_swap w vj) am_refl
  exact ⟨s,t,L,R,E,M,K,W,I,J,N,hs,ae,st,hL,⟨x,y,h,u,r,j,left,base,lx,yh,pu,sx,an_swap w jR⟩,
    LM,(ag_rows w am_refl am_refl same).mp RE,kL,pK,kE,pI,nn,bL,bE⟩

#print axioms blf_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
