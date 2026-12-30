import BYdHit
import BYdStride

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

/-- Every eligible endpoint works. There is no choice of point,
    slope or seed before fixing the two readings and the threshold. -/
theorem byd_window (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (wide : BCeWide Q e o r p) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (orig : BMvRead Q e o A B p i (fun _ _ => False) G n u)
    (hk : rc_count Q e o k) (atp : BKAt Q e o G n p z) (big : ¬ Box Q e o z k) :
    ∀ C t, BZkRead Q e o r C (BYdHit Q e o A B p i G n u k) t ↔
      BZkRead Q e o r C (BUPoint Q e o A B) t := by
  have eq := fun x y (pair : BCeIn Q e o r x y) =>
    byd_hit w hA hB data hi hp hr ar br wide pair hn nn hk atp big orig
  exact fun _ _ => ⟨bzk_extend w (bo_inside w) (fun _ _ h => (eq _ _ h).mp),
    bzk_extend w (bo_inside w) (fun _ _ h => (eq _ _ h).mpr)⟩

/-- Use every wide prime outside the prescribed support and every
    endpoint at which the stride clears the requested magnitude. -/
def BYdSpan (Q : X → X → Prop) (e o A B i : X) (G : X → X → Prop)
    (s : X) (C : X → Prop) (t : X) : Prop :=
  ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
    ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s → BCeWide Q e o r p →
      ∀ k n u z, rc_count Q e o k → rc_count Q e o n → ¬ SameRow Q n o →
        BMvRead Q e o A B p i (fun _ _ => False) G n u →
        BKAt Q e o G n p z → ¬ Box Q e o z k →
          BZkRead Q e o r C (BYdHit Q e o A B p i G n u k) t

/-- For every choice of depth, spacing, lower endpoint and magnitude
    there are qualifying readings, fixed before any query. -/
theorem byd_late (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (hb : rc_count Q e o b) (hk : rc_count Q e o k) :
    ∃ n u z, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BMvRead Q e o A B p i (fun _ _ => False) G n u ∧
      BKAt Q e o G n p z ∧ ¬ Box Q e o z k := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨n,z,hn,nn,bn,atp,big⟩ := byd_stride w hA hB mask nh path hb hk p hp.1 hp.2.1
  obtain ⟨_,grid,_,_⟩ := bu_count w hA hB hp
  obtain ⟨m,c,r,pp,scan,_⟩ := bv_first grid
  have read : BARead Q e o A B p (fun _ _ => False) c r := ⟨m,pp,scan⟩
  obtain ⟨u,orig⟩ := (byd_supply w data hp hi read hn nn).1
  exact ⟨n,u,z,hn,nn,bn,orig,atp,big⟩

#print axioms byd_window
#print axioms BYdSpan
#print axioms byd_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
