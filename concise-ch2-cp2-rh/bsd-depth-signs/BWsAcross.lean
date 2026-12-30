import BWsPass
import BWsKeep
import BWsEqual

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

/-- Keep precisely the primes supplying a negative terminal entry
    through n. The terminal reading of the charge is unchanged. -/
theorem bws_filter (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (same : BOAgree Q e o G H)
    (tu : CountDvd Q e o t u)
    (keep : (∀ p, CountPrime Q e o p → Within Q e o p n →
      (¬ CountDvd Q e o p u ↔ ¬ CountDvd Q e o p t ∧ BWsSeen Q e o G n p)))
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (left : BNpOnly Q e o (BSpRough Q e o t G) d x)
    (right : BNpOnly Q e o (BSpRough Q e o u H) d y) :
    SameRow Q x y ∨ (rc_count Q e o x ∧ rc_count Q e o y) := by
  rcases left with ⟨power,part⟩|⟨none,xo⟩
  · obtain ⟨_,other⟩ := right.resolve_right (fun no => no.1 power)
    rcases part with ⟨miss,xo⟩|⟨ok,hit⟩
    · have yo := (other.resolve_right (fun good =>
        miss (fun p hp pd pt => good.1 p hp pd (cd_trans w pt tu)))).2
      exact .inl (am_trans xo (am_rev yo))
    rcases other with ⟨miss,yo⟩|⟨_,read⟩
    · rcases bsp_compare w (show rc_count Q e o o from rc_null am_refl) (data.2.1 d x hd nd hit) with
        ⟨z,hz,oz⟩|neg
      · exact .inr ⟨count_add w (rc_null am_refl) hz oz,rc_null yo⟩
      obtain ⟨p,i,hp,pow,ni⟩ := power
      refine (miss ?_).elim
      intro q hq qd
      have pq := bnp_power_prime w hp pow hq qd
      exact (keep q hq (within_trans w (divisor_within w hq.1 nd qd) dn)).mpr
        ⟨ok q hq qd,i,d,x,rpow_move w pow pq am_refl am_refl,ni,dn,hit,neg⟩
    exact .inl (same d x y hd nd hit read)
  exact .inl (am_trans xo (am_rev (right.resolve_left (fun good => none good.1)).2))

/-- A loss of at most r/k across r passes. The earlier weight
    uses only the primes seen in the terminal negative reading. -/
theorem bws_across (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e)
    (path : BORepeat Q e o F i G) (early : BORepeat Q e o F j H)
    (hr : rc_count Q e o r) (jr : IntrinsicSum Q j r i)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (tu : CountDvd Q e o t u)
    (keep : (∀ p, CountPrime Q e o p → Within Q e o p n →
      (¬ CountDvd Q e o p u ↔ ¬ CountDvd Q e o p t ∧ BWsSeen Q e o G n p)))
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Within Q e o k p)
    (hd : rc_count Q e o d) (dr : IntrinsicSum Q d r k)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (cover : BACovers Q e o n l)
    (first : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o u H)) l) o n x)
    (last : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l) o n y)
    (kx : am_mul Q e o k x a) (dy : am_mul Q e o d y b) : Within Q e o b a := by
  obtain ⟨I,more⟩ := bo_supply (F := H) hr
  have joined := bsp_join w early more jr
  have same := (bo_layers w data data path joined am_refl).mpr
    (fun m _ _ hm nm => data.2.2 m m _ _ hm nm am_refl)
  have src := (bo_layer w data path).2
  have left := bnp_only w (bsp_rough_data w src ht nt)
  have right := bnp_only w (bsp_rough_data w (bo_layer w data joined).2 hu nu)
  obtain ⟨z,other⟩ := ba_supply w right hn hl cover
  have yz := bws_equal w left right hn hl nl cover
    (fun _ _ _ => bws_filter w src same tu keep) last other
  exact bws_pass w (bo_layer w data early).2 (bk_unit w one early) more hu nu hk
    (fun p hp miss => big p hp (fun pt => miss (cd_trans w pt tu))) hl cover hn nl nk hd dr
    first other kx (am_move w dy am_refl yz am_refl)

#print axioms bws_filter
#print axioms bws_across
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
