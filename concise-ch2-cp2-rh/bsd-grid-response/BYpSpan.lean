import BYpAcross
import BYdSeeds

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

/-- The same responses used for fading, now read with the total's
    index fixed before the prime. The original family F stays fixed. -/
def BYpSpan (Q : X → X → Prop) (e o A B i : X) (F G : X → X → Prop)
    (T : X → Prop) (z : X) : Prop :=
  ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o n a ∧
        BVOutside Q e o (fun p =>
          ∃ N v k, BYpRead Q e o A B p i F G a N v k ∧
            BZkRead Q e o r T (fun x y => F x y ∨ BYpHit Q e o A B p i F G N v k x y) z)

theorem byp_span (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (marks : BCuList Q e o A B j F)
    (across : BYpAcross Q e o A B i F G l) :
    BYpSpan Q e o A B i F G C z ↔ BZkBox Q e o A B C z := by
  constructor
  · rintro ⟨r,hr,ar,br,all⟩
    obtain ⟨a,ha,_,_,out⟩ := all e (count_one w) (am_one_live w)
    obtain ⟨s,hs,_,_,inside⟩ := bce_cover w hA hB marks
    obtain ⟨t,ht,rt,st⟩ := bzk_gather w hr hs
    obtain ⟨p,_,hp,_,wide,N,v,k,read,yes⟩ := bv_witness w (bv_join w (bce_wide w ht) out)
    have list := bce_candidates marks (fun x y xy => bce_extend w st (inside x y xy))
    have hk := count_mul w ha ha read.2.2.2.2.1
    have sub := byp_sub w data hi marks ht (be_extent w rt ar) (be_extent w rt br)
      list hp wide read.1 read.2.1 read.2.2.2.2.2 hk
    exact ⟨r,hr,ar,br,bzk_extend w (bo_inside w)
      (fun _ _ h => sub _ _ (bce_extend w rt h)) yes⟩
  rintro ⟨r,hr,ar,br,read⟩
  refine ⟨r,hr,ar,br,?_⟩
  intro n hn nn
  obtain ⟨a,_,ha,na,nA,_,_,out⟩ := across n hn nn
  refine ⟨a,ha,na,nA,bv_map (out r hr) ?_⟩
  rintro p hp ⟨N,v,k,base,_,eq⟩
  exact ⟨N,v,k,base,(eq C z).mpr read⟩

/-- All chains, old marks and strict extensions are tested on that
    same grid response, for the original layer i. -/
theorem byp_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pick : BVPick Q e o A B j C F)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (across : BYpAcross Q e o A B i F G l) :
    (∀ s, BUIndependent Q e o A B s ↔ ∃ T, BZkChain Q e o (BYpSpan Q e o A B i F G) s T) ∧
    ∃ T, (∀ x, T x ↔ ∃ y, F x y) ∧ (∀ z, BYpSpan Q e o A B i F G T z ↔ C z) ∧
      ∀ x, BZkStep Q (BYpSpan Q e o A B i F G) T x ↔
        BULive Q e o A B x ∧ BUFree Q e o A B C x := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have obs := fun T z => byp_span (C:=T) (z:=z) w hA hB data hi (bsg_marks w pick) across
  constructor
  · intro s
    constructor
    · rintro ⟨H,chain⟩
      obtain ⟨T,steps,_⟩ := bzk_lift w hA hB obs chain
      exact ⟨T,steps⟩
    rintro ⟨T,steps⟩
    obtain ⟨H,chain,_⟩ := bzk_restore w hA hB obs steps
    exact ⟨H,chain⟩
  obtain ⟨T,seeds,all⟩ := byd_seeds w hA hB mask nh pick
  have old := (all i G e path (count_one w) (am_one_live w)).2.1
  have same := fun z => ((obs T z).trans
    (byd_span (C:=T) (t:=z) w hA hB mask nh path (count_one w) (am_one_live w)).symm).trans (old z)
  have closed := (bu_closed w (bv_forget w pick).1).2
  exact ⟨T,seeds,same,fun _ => bzk_step w hA hB obs closed same⟩

#print axioms BYpSpan
#print axioms byp_span
#print axioms byp_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
