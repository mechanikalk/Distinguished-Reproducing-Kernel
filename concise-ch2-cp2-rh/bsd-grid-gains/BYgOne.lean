import BYgAdd
import BYgRigid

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

/-- A unit increase in attainable sizes with one extra seed. -/
def BYgOne (Q : X → X → Prop) (e o : X) (C : X → Prop) (x r c : X)
    (H : X → X → Prop) : Prop :=
  BYgGain Q e o r c e H C (fun a => C a ∨ SameRow Q x a)

theorem byg_insert (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (eq : ∀ x y, BCeIn Q e o r x y → (H x y ↔ BUPoint Q e o A B x y))
    (pt : BUPoint Q e o A B x y) (here : BCeIn Q e o r x y)
    (no : ¬ BZkBox Q e o A B C x) : BYgOne Q e o C x r c H := by
  have start := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have list := bcu_insert (bcu_empty am_refl) start pt (fun _ _ bad => bad.elim)
  refine byg_add w hr ar br eq (fun u v seed xy hit _ first _ _ =>
    first u v (.inl seed) xy hit) list ?_ ?_
  · rintro a b (bad|⟨ax,by'⟩)
    · exact bad.elim
    exact ⟨bce_move w here (am_rev ax) (am_rev by'),fun _ first move _ =>
      move x a (first x y (.inr am_refl) here pt) (am_rev ax)⟩
  rintro a b (bad|⟨ax,_⟩) back
  · exact bad
  exact no ((bzk_closed w).2.1 a x back ax)

theorem byg_one (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (live : BULive Q e o A B x) (no : ¬ BZkBox Q e o A B C x) :
    BYgLate Q e o f K L A B h (BYgOne Q e o C x) := by
  obtain ⟨y,pt⟩ := live
  obtain ⟨d,hd,pair⟩ := bce_clear w pt.1 pt.2.1
  exact byg_late w kc lc hA hB mask nh hd (fun _ _ _ hr ar br dr eq =>
    byg_insert w hr ar br eq pt (bce_extend w dr pair) no)

/-- Even if the lists and primes vary, gains at unbounded radii
    recover a live seed outside the entire old line closure. -/
theorem byg_fresh (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYgOften Q e o f K L A B h i G (BYgOne Q e o C x) ↔
      BULive Q e o A B x ∧ ¬ BZkBox Q e o A B C x := by
  constructor
  · intro often
    obtain ⟨start,no⟩ := byg_rigid (x:=x) (C:=C) w kc lc mask path (fun _ hit => hit) often
    exact ⟨(bzk_closed w).1 x start,no⟩
  rintro ⟨live,no⟩
  exact byg_often w path (byg_one w kc lc hA hB mask nh live no)

#print axioms BYgOne
#print axioms byg_insert
#print axioms byg_one
#print axioms byg_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
