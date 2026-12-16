import SignedReversible

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

/-- Orthogonality from the incidence alone. A blank direction must be
    treated separately since every ray then misses a common contact. -/
theorem hs_quiet_read (w : rw_marked Q e o f M D P) :
    (Origin Q y ∨ sx_quiet Q y x) ↔ ap_value Q e o x y o := by
  constructor
  · rintro (oy|quiet)
    · exact ap_null w oy x
    exact ap_change w (ap_zero w y)
      (fun t rt => ⟨fun h => (quiet t rt h).elim,fun h => (ra_origin w t h).elim⟩)
  intro h
  rcases ag_classify w y with oy|⟨t,yt⟩
  · exact .inl oy
  have same := ap_equal w (fun oy => oy t yt) h (ap_zero w y)
  exact .inr (fun u ru xu => ra_origin w u ((same u ru).mp xu))

/-- A reversible pair cannot change whether the first argument is blank.
    In contrast the full exchange relates the two orthogonal positions
    (e,o) and (o,e). -/
theorem hs_reversible_gap (w : rw_marked Q e o f M D P) :
    hs_reversible Q (fun x _ => Origin Q x) ∧ ¬ hs_transport Q (fun x _ => Origin Q x) := by
  constructor
  · intro Z tests x y _ onto v k u t l _
    have p := tests o (ra_origin w)
    constructor
    · intro ou s
      obtain ⟨j,r⟩ := onto s
      exact fun hit => ou j ((p.2.2.2 l r).mpr hit)
    intro ov j
    obtain ⟨s,r⟩ := p.1 y x j
    exact fun hit => ov s ((p.2.2.2 l r).mp hit)
  intro h
  have eq := hs_transport_reduce w h (ap_null w (ra_origin w) e)
  exact am_one_live w ((am_is_zero w).mp (eq.mpr (ra_origin w)))

/-- Precisely what the reversible exchanges leave to be checked.
    Every nonzero reading has already been dealt with by two bijections. -/
theorem hs_reversible_iff (w : rw_marked Q e o f M D P) :
    hs_transport Q R ↔ hs_reversible Q R ∧
      ∀ x y, (Origin Q y ∨ sx_quiet Q y x) → (R x y ↔ R o o) := by
  constructor
  · intro h
    refine ⟨fun Z p x y _ _ => h Z p x y,?_⟩
    intro x y quiet
    exact (hs_transport_reduce w h ((hs_quiet_read w).mp quiet)).trans
      (hs_transport_reduce w h (ap_zero w o)).symm
  rintro ⟨h,flat⟩
  apply (hs_transport_iff w).mpr
  intro x y a xy
  rcases ro_cases w a with ao|na
  · have l := ap_compat w xy am_refl am_refl ao
    have r := ap_compat w (ap_scalar w xy.1) am_refl am_refl ao
    exact (flat x y ((hs_quiet_read w).mpr l)).trans (flat a e ((hs_quiet_read w).mpr r)).symm
  exact hs_reversible_reduce w h xy na

/-- Recover a scalar by reversible comparisons on nonorthogonal pairs.
    At the remaining positions the answer is exactly the blank row. -/
theorem hs_reversible_label (w : rw_marked Q e o f M D P) :
    hs_label Q e x y a ↔ Aligned Q e a ∧
      ((Origin Q y ∨ sx_quiet Q y x) ∧ Origin Q a ∨
        (¬ Origin Q a ∧ ∀ R, hs_reversible Q R → (R x y ↔ R a e))) := by
  refine (hs_label_iff w).symm.trans ?_
  constructor
  · intro xy
    refine ⟨xy.1,?_⟩
    rcases ro_cases w a with ao|na
    · exact .inl ⟨(hs_quiet_read w).mpr (ap_compat w xy am_refl am_refl ao),
        (am_is_zero w).mpr ao⟩
    exact .inr ⟨fun oa => na ((am_is_zero w).mp oa),fun _ h => hs_reversible_reduce w h xy na⟩
  rintro ⟨ra,⟨q,oa⟩|⟨_,all⟩⟩
  · exact ap_compat w ((hs_quiet_read w).mp q) am_refl am_refl (am_rev ((am_is_zero w).mp oa))
  exact (all _ ((hs_reversible_iff w).mp (hs_transport_value w a)).1).mpr (ap_scalar w ra)

#print axioms hs_quiet_read
#print axioms hs_reversible_gap
#print axioms hs_reversible_iff
#print axioms hs_reversible_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
