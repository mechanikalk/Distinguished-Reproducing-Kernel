import BYgOften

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

/-- Every eligible grid works unchanged for every other layer of
    this coefficient, including the same terminal count. -/
theorem byg_fixed (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (grid : BYgGrid Q e o A B h i G p m r c)
    (other : BORepeat Q e o (BUCoeff Q e o A B h) j H) :
    BYgGrid Q e o A B h j H p m r c := by
  obtain ⟨s,scan⟩ := byg_count w kc lc mask path grid
  obtain ⟨hp,ph,pp,top,hc,_⟩ := grid
  have hA := be_integer w top.2.1.1
  have hB := be_integer w top.2.1.2.1
  have data := (bo_layer w (bu_reading w hA hB mask).1 other).2
  obtain ⟨v,hv⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨t,pj⟩ := (an_group w).reversible.toProbeSum.total p j
  have jump := (bgd_jump w data hp hv).mpr am_refl
  exact ⟨hp,ph,pp,top,hc,v,t,jump,pj,(bye_end w kc lc hA hB mask hp ph pp
    (bv_scan scan (fun _ => (bb_hit w kc lc).symm)) other pj v).mp jump⟩

/-- On this precise grid the ceiling never omits an attainable size.
    Even the local gain can be read in the original box alone. -/
theorem byg_plain (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (grid : BYgGrid Q e o A B h i G p m r c) :
    BYgGain Q e o r c k (BYePoint Q e o p m (BBHit Q e o f K L A B p)) C H' ↔
      ∀ n d, rc_count Q e o n → IntrinsicSum Q n k d →
        BYgPack Q e o r (BUPoint Q e o A B) C n → BYgPack Q e o r (BUPoint Q e o A B) H' d := by
  obtain ⟨s,scan⟩ := byg_count w kc lc mask path grid
  obtain ⟨hp,_,pp,⟨hr,⟨ar,br,wide⟩,_⟩,_⟩ := grid
  refine (byg_gain w (fun _ _ pair => bye_point w kc lc hr ar br hp wide pp pair)).trans ?_
  exact ⟨fun up n d hn nd a => up n d hn (byg_limit w hr ar br hp wide pp scan a) nd a,
    fun up n d hn _ nd a => up n d hn nd a⟩

/-- Changing the layer preserves every fixed test of the radius, count
    and observed pairs. Keep even the same prime for each lower bound. -/
theorem byg_transfer (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (test : X → X → (X → X → Prop) → Prop) :
    BYgOften Q e o f K L A B h i G test ↔ BYgOften Q e o f K L A B h j H test := by
  constructor
  · intro hits b hb
    obtain ⟨p,m,r,c,br,grid,ok⟩ := hits b hb
    exact ⟨p,m,r,c,br,byg_fixed w kc lc mask path grid other,ok⟩
  intro hits b hb
  obtain ⟨p,m,r,c,br,grid,ok⟩ := hits b hb
  exact ⟨p,m,r,c,br,byg_fixed w kc lc mask other grid path,ok⟩

#print axioms byg_fixed
#print axioms byg_plain
#print axioms byg_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
