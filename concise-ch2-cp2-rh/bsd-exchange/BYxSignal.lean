import BYwModel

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

/-- One reading and one threshold supply the two bounded line tests. -/
def BYxMeet (Q : X → X → Prop) (e o A B i : X) (G : X → X → Prop)
    (C H : X → Prop) (r p N v k : X) : Prop :=
  ∃ z, BZkRead Q e o r C (BYpHit Q e o A B p i (fun _ _ => False) G N v k) z ∧
    BZkRead Q e o r H (BYpHit Q e o A B p i (fun _ _ => False) G N v k) z

def BYxClear (Q : X → X → Prop) (e o A B i : X) (G : X → X → Prop)
    (C H : X → Prop) (r p b : X) : Prop :=
  ∀ a N v k, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o b a →
    BYpRead Q e o A B p i (fun _ _ => False) G a N v k →
      ¬ BYxMeet Q e o A B i G C H r p N v k

/-- The prime exclusion is fixed at the box, before the layer, the
    endpoint or either family. At the given reading the multiplier is
    precisely p on the original signed total. -/
def BYxExact (Q : X → X → Prop) (e o A B r p : X) : Prop :=
  ∀ i G, rc_count Q e o i → BOData Q e o G →
    ∀ a N v k, rc_count Q e o a → ¬ SameRow Q a o →
      BYpRead Q e o A B p i (fun _ _ => False) G a N v k →
      ∀ u δ, BOTotal Q e o G a u → am_mul Q e o p u δ →
        ∀ C H : X → Prop, BYxMeet Q e o A B i G C H r p N v k ↔
          ¬ Box Q e o δ k ∧
          ∃ z, BZkRead Q e o r C (BUPoint Q e o A B) z ∧
            BZkRead Q e o r H (BUPoint Q e o A B) z

theorem byx_wide (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r) :
    BVOutside Q e o (BYxExact Q e o A B r) := by
  have empty := bcu_empty (A:=A) (B:=B) (e:=e) (o:=o) (s:=o) (Q:=Q) am_refl
  have list := bce_candidates (r:=r) empty (fun _ _ h => h.elim)
  refine bv_map (bce_wide w hr) ?_
  intro p hp wide i G hi data a N v k ha na read u δ orig pu C H
  have hk := count_mul w ha ha read.2.2.2.2.1
  obtain ⟨z,atp⟩ := (bk_at_data w data read.1).1 p hp.1 hp.2.1
  obtain ⟨s,b,hs,se,pa,bs⟩ := read.2.2.2.1
  have pz := bsl_endpoint w data hp.1 hp.2.1 ha hs se pa bs orig atp
  have eq := am_congr w pu pz am_refl am_refl
  have back := byp_sub w data hi empty hr ar br list hp wide read.1 read.2.1
    read.2.2.2.2.2 hk
  constructor
  · rintro ⟨t,ct,ht⟩
    obtain ⟨x,y,_,_,hit⟩ := bzk_seed ct
    have big := byp_effect w (be_integer w ar) (be_integer w br) data hi hp read hk atp hit
    exact ⟨fun box => big (bo_box w eq box),t,
      bzk_extend w (bo_inside w) (fun _ _ xy h => back _ _ xy (.inr h)) ct,
      bzk_extend w (bo_inside w) (fun _ _ xy h => back _ _ xy (.inr h)) ht⟩
  rintro ⟨big,t,ct,ht⟩
  have test := byp_hit w data hi empty hr ar br list hp wide read.1 read.2.1
    read.2.2.2.2.2 hk atp (fun box => big (bo_box w (am_rev eq) box))
  exact ⟨t,bzk_extend w (bo_inside w)
    (fun _ _ xy h => ((test _ _ xy).mpr h).elim (fun bad => bad.elim) (fun ok => ok)) ct,
    bzk_extend w (bo_inside w)
    (fun _ _ xy h => ((test _ _ xy).mpr h).elim (fun bad => bad.elim) (fun ok => ok)) ht⟩

theorem byx_signal (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r) :
    BVOutside Q e o (fun p => ∀ a N v k, rc_count Q e o a → ¬ SameRow Q a o →
      BYpRead Q e o A B p i (fun _ _ => False) G a N v k →
      ∀ C H' : X → Prop, BYxMeet Q e o A B i G C H' r p N v k ↔
        (∃ x y, BYpHit Q e o A B p i (fun _ _ => False) G N v k x y) ∧
        ∃ z, BZkRead Q e o r C (BUPoint Q e o A B) z ∧
          BZkRead Q e o r H' (BUPoint Q e o A B) z) := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  refine bv_map (byx_wide w hr ar br) ?_
  intro p hp all a N v k ha na read C H'
  obtain ⟨u,orig⟩ := (bo_sum_data w (bo_sum_data w data)).1 a ha na
  obtain ⟨δ,atp⟩ := (bk_at_data w data read.1).1 p hp.1 hp.2.1
  obtain ⟨s,b,hs,se,pa,bs⟩ := read.2.2.2.1
  have pu := bsl_endpoint w data hp.1 hp.2.1 ha hs se pa bs orig atp
  have eq := all i G hi data a N v k ha na read u δ orig pu C H'
  constructor
  · intro meet
    have both := (eq.mp meet).2
    obtain ⟨_,ct,_⟩ := meet
    obtain ⟨x,y,_,_,hit⟩ := bzk_seed ct
    exact ⟨⟨x,y,hit⟩,both⟩
  rintro ⟨⟨x,y,hit⟩,both⟩
  exact eq.mpr ⟨byp_effect w hA hB data hi hp read
    (count_mul w ha ha read.2.2.2.2.1) atp hit,both⟩

#print axioms BYxMeet
#print axioms BYxClear
#print axioms BYxExact
#print axioms byx_wide
#print axioms byx_signal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
