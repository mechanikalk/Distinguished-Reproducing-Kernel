import BYdRank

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The depth of the row plays no role in counting marked cells.
    A single free enlargement can supply any prescribed loss even
    when all these positions fail the next extension test. -/
theorem byd_inside (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B z)
    (free : BUFree Q e o A B C z) (hi : rc_count Q e o i) :
    ∃ F, BCuList Q e o A B i F ∧
      ∀ u v, F u v → BSrPoles Q e o A B t u ∧ BUSpan Q e o A B C z u ∧
        BUFree Q e o A B C u ∧ ¬ BUFree Q e o A B (BUSpan Q e o A B C z) u := by
  have grp := an_group w
  obtain ⟨x,ix⟩ := grp.reversible.toProbeSum.total i e
  obtain ⟨s,_,F,_,list,_,_,grid,all⟩ := bsr_single w hA hB mask nh ht nt closed pt free
    (rc_succ hi ix) (roc_live w hi ix) (count_one w) (am_one_live w) ⟨i,hi,an_swap w ix⟩
  obtain ⟨l,sl⟩ := grp.reversible.toProbeSum.total s e
  obtain ⟨p,_,hp,_,⟨N,a,_,r,_,count,read,_,ax,_⟩,m,b,u,J,pp,scan,total,bl⟩ :=
    bv_witness w (bv_join w grid (bcu_loss_count w hA hB list sl))
  obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
  have same := am_trans (am_rev (unique p J am_refl total)) (unique p N am_refl count)
  have ab := (ba_single w read (show BARead Q e o A B p F b u from ⟨m,pp,scan⟩)).1
  have lx := grp.cancel bl ((ag_rows w ab am_refl am_refl).mp ax) same
  exact ⟨F,bcu_index w list (rc_injective w sl ix lx),all⟩

#print axioms byd_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
