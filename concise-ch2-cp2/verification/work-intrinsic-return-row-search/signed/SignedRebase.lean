import SignedDecoder
import SignedFlipReturn
import ReturnRowAcross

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
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}

/-- Changing names for zero and the unit is legitimate even in the
    clauses asking for an exact endpoint. Use saturation of the motion. -/
theorem hs_rebase_mul (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j) (yz : SameRow Q y z)
    (h : am_mul Q a b k x y) : am_mul Q i j k x z := by
  rcases h with ⟨kb,yb⟩|⟨A,B,p,ak,xy⟩
  · exact .inl ⟨am_trans kb bj,am_trans (am_rev yz) (am_trans yb bj)⟩
  obtain ⟨V,s,m⟩ := am_full (am_exact w p)
  exact .inr ⟨V,B,pmv_of s,m _ _ _ _ ak ai am_refl,m _ _ _ _ xy am_refl yz⟩

theorem hs_rebase_recip (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_recip Q a b x y) : ac_recip Q i j x y := by
  rcases h with ⟨xb,yb⟩|xy
  · exact .inl ⟨am_trans xb bj,am_trans yb bj⟩
  exact .inr (hs_rebase_mul w ai bj ai xy)

theorem hs_rebase_value (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ap_value Q a b x y z) : ap_value Q i j x y z :=
  ⟨(ir_aligned (dc_rows w.1) ai am_refl).mp h.1,
    fun m => h.2 (hs_rebase_mul w (am_rev ai) (am_rev bj) am_refl m)⟩

theorem hs_rebase_shift (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_shift Q a b x z) : ac_shift Q i j x z := by
  obtain ⟨u,v,s,p,q⟩ := h
  exact ⟨u,v,(ag_rows w ai am_refl am_refl).mp s,
    hs_rebase_mul w ai bj am_refl p,hs_rebase_mul w ai bj am_refl q⟩

theorem hs_rebase_compact (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_compact Q a b x y z) : ac_compact Q i j x y z := by
  obtain ⟨c,v,s⟩ := h
  exact ⟨c,hs_rebase_value w ai bj v,hs_rebase_shift w ai bj s⟩

theorem hs_rebase_partner (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_partner Q a b x y z) : ac_partner Q i j x y z := by
  obtain ⟨c,d,t,v,s,g,r⟩ := h
  exact ⟨c,d,t,hs_rebase_value w ai bj v,(ag_rows w am_refl am_refl bj).mp s,
    hs_rebase_shift w ai bj g,hs_rebase_recip w ai bj r⟩

/-- A change of representative preserves the actual return test. -/
theorem hs_rebase_solution (sol : rax_solution Q e K L) (ei : SameRow Q e i) :
    rax_solution Q i K L := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have w' := rw_across (dc_rows w.1) ei am_refl am_refl w
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,_,_,_,w',
    fun x y z => (k x y z).trans ⟨hs_rebase_compact w ei am_refl,
      hs_rebase_compact w (am_rev ei) am_refl⟩,
    fun x y z => (l x y z).trans ⟨hs_rebase_partner w ei am_refl,
      hs_rebase_partner w (am_rev ei) am_refl⟩⟩)

/-- A constant row on the reciprocal face singles out exactly the
    same class of unit names as a constant row on the compact face. -/
theorem hs_partner_unit (w : rw_marked Q e o f M D P)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    hs_unit L i ↔ SameRow Q e i := by
  constructor
  · rintro ⟨u,h⟩
    exact ac_partner_unique w (ac_unit w (ap_null w (ra_origin w) u)).2 ((second u o i).mp (h o))
  intro ei
  refine ⟨o,?_⟩
  intro x
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (second o x i).mpr ⟨o,o,e,ap_zero w x,(zero o).1,
    ⟨e,e,(zero e).2,am_one_left,am_one_left⟩,
    .inr (am_move w (am_one_right w am_unit) am_refl ei am_refl)⟩

theorem hs_common_unit (sol : rax_solution Q e K L) :
    (hs_unit K i ↔ SameRow Q e i) ∧ (hs_unit L i ↔ SameRow Q e i) := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨hs_unit_iff w k,hs_partner_unit w l⟩

/-- Complete list of relation and mark choices for these tables. -/
theorem hs_all_presentations (sol : rax_solution Q e K L) :
    rax_solution R i K L ↔ hs_unit K i ∧ (Equivalent R (Links K) ∨ Equivalent R (Links L)) := by
  constructor
  · intro h
    have u : hs_unit K i := (hs_common_unit h).1.mpr am_refl
    have r := hs_rebase_solution sol ((hs_common_unit sol).1.mp u)
    exact ⟨u,(hs_input_faces r).mp h⟩
  rintro ⟨u,d⟩
  exact (hs_input_faces (hs_rebase_solution sol ((hs_common_unit sol).1.mp u))).mpr d

#print axioms hs_rebase_mul
#print axioms hs_rebase_recip
#print axioms hs_rebase_value
#print axioms hs_rebase_shift
#print axioms hs_rebase_compact
#print axioms hs_rebase_partner
#print axioms hs_rebase_solution
#print axioms hs_partner_unit
#print axioms hs_common_unit
#print axioms hs_all_presentations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
