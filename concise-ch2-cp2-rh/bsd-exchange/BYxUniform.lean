import BYxTail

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

/-- One cutoff for every prime outside the finite exclusion.
    Both may depend on the radius. -/
def BYxUniform (Q : X → X → Prop) (e o A B i : X) (G : X → X → Prop)
    (C H : X → Prop) : Prop :=
  ∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
    ∃ b, rc_count Q e o b ∧ BVOutside Q e o (fun p => BYxClear Q e o A B i G C H r p b)

/-- A common recovery in one box must recur beyond any proposed
    common cutoff. The endpoint is chosen before the prime. -/
theorem byx_recur (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (across : BYpAcross Q e o A B i (fun _ _ => False) G l)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (common : ∃ z, BZkRead Q e o r C (BUPoint Q e o A B) z ∧
      BZkRead Q e o r H' (BUPoint Q e o A B) z)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ a b, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o n a ∧
      am_mul Q e o l n b ∧ Within Q e o a b ∧ BVOutside Q e o (fun p =>
        ∃ N v k, BYpRead Q e o A B p i (fun _ _ => False) G a N v k ∧
          BYxMeet Q e o A B i G C H' r p N v k) := by
  obtain ⟨a,b,ha,na,le,ln,ab,all⟩ := across n hn nn
  refine ⟨a,b,ha,na,le,ln,ab,bv_map (bv_join w (all r hr)
    (byx_signal w hA hB mask path hr ar br)) ?_⟩
  rintro p _ ⟨⟨N,v,k,read,hit,_⟩,test⟩
  exact ⟨N,v,k,read,(test a N v k ha na read C H').mpr ⟨hit,common⟩⟩

theorem byx_common (w : rw_marked Q e o f M D P)
    (left : BZkBox Q e o A B C z) (right : BZkBox Q e o A B H' z) :
    ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
      BZkRead Q e o r C (BUPoint Q e o A B) z ∧
      BZkRead Q e o r H' (BUPoint Q e o A B) z := by
  obtain ⟨s,hs,as',bs,cs⟩ := left
  obtain ⟨t,ht,_,_,dt⟩ := right
  obtain ⟨r,hr,sr,tr⟩ := bzk_gather w hs ht
  exact ⟨r,hr,be_extent w sr as',be_extent w sr bs,
    bzk_extend w sr (fun _ _ _ h => h) cs,bzk_extend w tr (fun _ _ _ h => h) dt⟩

/-- The order with the cutoff before the prime detects precisely
    whether the two full recoveries are disjoint. -/
theorem byx_uniform (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (across : BYpAcross Q e o A B i (fun _ _ => False) G l) :
    BYxUniform Q e o A B i G C H' ↔
      ∀ z, BZkBox Q e o A B H' z → ¬ BZkBox Q e o A B C z := by
  constructor
  · intro test z right left
    obtain ⟨r,hr,ar,br,ct,dt⟩ := byx_common w left right
    obtain ⟨b,hb,tail⟩ := test r hr ar br
    obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
    obtain ⟨a,_,ha,na,le,_,_,out⟩ :=
      byx_recur (C:=C) (H':=H') w hA hB mask path across hr ar br ⟨z,ct,dt⟩
        (rc_succ hb bn) (roc_live w hb bn)
    obtain ⟨_,_,_,_,clear,N,v,k,read,meet⟩ := bv_witness w (bv_join w tail out)
    exact clear a N v k ha na (within_trans w ⟨e,count_one w,bn⟩ le) read meet
  intro apart r hr ar br
  refine ⟨o,rc_null am_refl,bv_map (byx_signal w hA hB mask path hr ar br) ?_⟩
  intro p _ test a N v k ha na _ read meet
  obtain ⟨z,ct,dt⟩ := ((test a N v k ha na read C H').mp meet).2
  exact apart z ⟨r,hr,ar,br,dt⟩ ⟨r,hr,ar,br,ct⟩

#print axioms BYxUniform
#print axioms byx_recur
#print axioms byx_common
#print axioms byx_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
