import LabelOperations
import LabelCentre

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- Test a proposed mark (y,x) from a single binary record B. The second
input must be live. Translate its column by y, apply every direction-
preserving turn of period dividing three, and translate back. -/
def LabelDecoder (B : X → X → Prop) (y x : X) : Prop :=
  (¬ ∀ t, ¬ B x t) ∧ ∀ A, LabelTurn B A → ∀ z u v p,
    B z x → LabelPlus B y z u → A u v → LabelPlus B y p v → B p x

/-- Every qualifying label gives the same test. The reader may supply
any presentation of its incidence predicate, with no equality axiom. -/
def LabelDecoding (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ (H : X → Prop) k,
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) H
    TraceOnlyPair T k → ∀ B : X → X → Prop,
      (∀ x y, B x y ↔ T x y k) → Equivalent Q (LabelDecoder B)

theorem label_decoding (w : rw_marked Q e o f M D P) (ee : Q e e)
    (fib : LabelFibreLaw Q e o K L) (agree : LabelAgreementLaw Q e o K L) :
    LabelDecoding Q e o K L := by
  intro H k T only B same
  have g := an_group w
  obtain ⟨sum,blank,turn,rot⟩ := label_operations w fib agree H k only B same
  obtain ⟨⟨b,wb⟩,_,eq,_⟩ := fib H k only
  have read : ∀ {z x h}, ap_value Q e o z x h → (B z x ↔ LabelCoefficients Q e o k h) :=
    fun {z x h} zx => (same z x).trans (eq z x h zx)
  intro y x
  apply (thermal_contact_one w ee).trans
  constructor
  · intro yx
    constructor
    · intro dead
      have xo := (am_is_zero w).mp ((blank x).mp dead)
      have xy := ap_swap w yx am_star_one
      exact am_one_live w (ap_unique w (ap_compat w xy xo am_refl am_refl) (ap_zero w y))
    intro A valid z u v p hit yz uv yp
    obtain ⟨r,cr,law⟩ := turn A valid
    obtain ⟨h,zx,_⟩ := ap_total w z x
    obtain ⟨j,px,_⟩ := ap_total w p x
    obtain ⟨m,eh⟩ := g.reversible.toProbeSum.total e h
    obtain ⟨n,ej⟩ := g.reversible.toProbeSum.total e j
    obtain ⟨l,rl,_⟩ := am_total w (cube_input w cr).1 m
    have ux := ap_add w yx zx ((sum _ _ _).mp yz) eh
    have vx := ap_add w yx px ((sum _ _ _).mp yp) ej
    have ln := ap_unique w (ap_linear w ux (law _ _ uv) rl) vx
    exact (read px).mpr (label_rotate w ((read zx).mp hit) cr eh ej
      (am_move w rl am_refl am_refl ln))
  rintro ⟨live,closed⟩
  have nx : ¬ Origin Q x := fun ox => live ((blank x).mpr ox)
  obtain ⟨a,yx,_⟩ := ap_total w y x
  suffices ae : SameRow Q a e from ap_compat w yx am_refl am_refl ae
  apply label_centre w yx.1 wb
  intro r h j m n cr wh ah aj rm
  obtain ⟨z,zx⟩ := rpb_fibre w nx wh.1
  obtain ⟨u,yz⟩ := g.reversible.toProbeSum.total y z
  obtain ⟨v,uv,_⟩ := am_total w (cube_input w cr).1 u
  obtain ⟨p,yp⟩ := g.reversible.onto y v
  have hit := closed _ (rot r cr) z u v p ((read zx).mpr wh)
    ((sum _ _ _).mpr yz) uv ((sum _ _ _).mpr yp)
  have vx := ap_linear w (ap_add w yx zx yz ah) uv rm
  obtain ⟨q,px,_⟩ := ap_total w p x
  obtain ⟨t,aq⟩ := g.reversible.toProbeSum.total a q
  have tn := ap_unique w (ap_add w yx px yp aq) vx
  exact (read (ap_compat w px am_refl am_refl (g.cancel aq aj tn))).mp hit

#print axioms label_decoding
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
