import SignedFlipGrid
import RowAreaReturn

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

theorem hs_flip_product (w : rw_marked Q e o f M D P)
    (h : am_mul Q e o a x y) : am_mul (po_flip Q o) e o a x y := by
  rcases h with ⟨ao,yo⟩|⟨H,J,m,ea,xy⟩
  · have p := (an_map w).1
    exact .inl ⟨(mi_rows w.1 p).mpr ao,(mi_rows w.1 p).mpr yo⟩
  exact .inr ⟨H,J,hs_flip_motion w m,ea,xy⟩

/-- Negate the scalar probe and its image together. Both contacts in
    the defining test for the pairing change columns in the same way. -/
theorem hs_flip_value (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) : ap_value (po_flip Q o) e o x y a := by
  have p := (an_map w).1
  refine ⟨(mi_align w.1 p).mpr h.1,?_⟩
  intro t b ty
  have m := au_mul (an_flip w).2.1 (hs_flip_product (hs_flip_marked w) ty)
  obtain ⟨s,ts⟩ := p.1.1 t
  obtain ⟨c,sy,_⟩ := am_total w ((p.1.2.2 ts e).mp (ad_axis w m)) y
  have bc := ad_right w (an_group w) ts m sy am_zero_left
  exact (rb_hit w.1 p bc x).trans ((h.2 sy).trans (rb_hit w.1 p ts a).symm)

theorem hs_flip_shift (w : rw_marked Q e o f M D P)
    (h : ac_shift Q e o a z) : ac_shift (po_flip Q o) e o a z := by
  obtain ⟨b,c,s,u,v⟩ := h
  exact ⟨b,c,((an_flip w).2.2.1 _ _ _).mpr s,hs_flip_product w u,hs_flip_product w v⟩

theorem hs_flip_compact (w : rw_marked Q e o f M D P)
    (h : ac_compact Q e o x y z) : ac_compact (po_flip Q o) e o x y z := by
  obtain ⟨a,v,s⟩ := h
  exact ⟨a,hs_flip_value w v,hs_flip_shift w s⟩

theorem hs_flip_partner (w : rw_marked Q e o f M D P)
    (h : ac_partner Q e o x y z) : ac_partner (po_flip Q o) e o x y z := by
  obtain ⟨a,b,c,v,s,g,r⟩ := h
  have p := (an_map w).1
  refine ⟨a,b,c,hs_flip_value w v,((an_flip w).2.2.1 _ _ _).mpr s,hs_flip_shift w g,?_⟩
  rcases r with ⟨co,zo⟩|cz
  · exact .inl ⟨(mi_rows w.1 p).mpr co,(mi_rows w.1 p).mpr zo⟩
  exact .inr (hs_flip_product w cz)

/-- The incoming contact changes polarity but both ordered output
    predicates are unchanged, including at their exceptional rows. -/
theorem hs_flip_fixed (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : au_fixed (po_flip Q o) e K L := by
  have r := hs_flip_marked w
  have d := (an_flip w).2.1
  exact ⟨o,f,_,D,P,r,
    fun x y z => (first x y z).trans
      ⟨hs_flip_compact w,fun h => au_compact d (hs_flip_compact r h)⟩,
    fun x y z => (second x y z).trans
      ⟨hs_flip_partner w,fun h => au_partner d (hs_flip_partner r h)⟩⟩

/-- Replace the disjunction of possible starting faces by two valid
    runs of the return rule, each recovering the same ordered pair. -/
theorem hs_both_inputs (sol : rax_solution Q e K L) :
    rax_solution (Links K) e K L ∧ rax_solution (Links L) e K L := by
  have h := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨o,f,M,D,P,w,first,second⟩ := h
  have orig : au_fixed Q e K L := ⟨o,f,M,D,P,w,first,second⟩
  have other := hs_flip_fixed w first second
  have back {R : X → X → Prop} (p : au_fixed R e K L) : rax_solution R e K L :=
    rax_solution_iff.mpr (au_criterion.mpr p)
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨back (au_transfer d orig),back (au_transfer t other)⟩
  exact ⟨back (au_transfer t other),back (au_transfer d orig)⟩

/-- For fixed output tables and a valid mark, the possible input
    relations are exactly the two readings. -/
theorem hs_input_faces (sol : rax_solution Q e K L) :
    rax_solution R e K L ↔ Equivalent R (Links K) ∨ Equivalent R (Links L) := by
  obtain ⟨k,l⟩ := hs_both_inputs sol
  constructor
  · rintro (⟨d,_⟩|⟨d,_⟩)
    · exact .inl d
    exact .inr d
  rintro (d|d)
  · exact .inl ⟨d,rax_recover.mp k⟩
  exact .inr ⟨d,rax_recover.mp l⟩

#print axioms hs_flip_product
#print axioms hs_flip_value
#print axioms hs_flip_shift
#print axioms hs_flip_compact
#print axioms hs_flip_partner
#print axioms hs_flip_fixed
#print axioms hs_both_inputs
#print axioms hs_input_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
