import SignedOrbitAnywhere
import SignedRawRead
import SignedFlipReturn
import ReturnDirectionBase
import RowAreaBase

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
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Move a column probe through the second leg. All the probes
    therefore return the same pairing value at both placements. -/
theorem hs_orbit_value (w : rw_marked Q e o f M D P) (h : sc_pair Q H G)
    (xu : H x u) (yv : G y v) (xy : ap_value Q e o x y a) :
    ap_value Q e o u v a := by
  refine ⟨xy.1,?_⟩
  intro t r tr
  obtain ⟨p,tp,_⟩ := am_total w (ad_axis w tr) y
  have g := sc_swap w.1 h
  obtain ⟨b,eb⟩ := g.1.1 e
  obtain ⟨j,pj⟩ := g.1.1 p
  have br := raq_cross w tp (am_of g eb yv) tr
  have rj := am_congr w br (am_of g eb pj) am_refl am_refl
  exact (rw_column w.1 rj).trans ((h.2.2 xu pj).symm.trans (xy.2 tp))

theorem hs_orbit_entries (s : rax_solution Q e K L) (h : sc_pair Q H G)
    (xu : H x u) (yv : G y v) (z : X) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  obtain ⟨_,_,_,_,_,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,xy,_⟩ := ap_total w x y
  have uv := hs_orbit_value w h xu yv xy
  obtain ⟨k₁,l₁⟩ := hs_raw_read w xy uv z
  obtain ⟨k₂,l₂⟩ := hs_raw_read w uv xy z
  exact ⟨(first x y z).trans (Iff.trans ⟨k₁,k₂⟩ (first u v z).symm),
    (second x y z).trans (Iff.trans ⟨l₁,l₂⟩ (second u v z).symm)⟩

/-- One forward contact implication suffices for both input orders
    and every output name on each of the two tables. -/
theorem hs_orbit_tables (s : rax_solution Q e K L) (m : pmv_pair Q H G) :
    dr_pair K H G ∧ dr_pair L H G := by
  obtain ⟨_,_,_,_,_,w⟩ := (rax_recover.mp s).1
  have h := am_exact w m
  have g := sc_swap w.1 h
  have ch : State.Covers H := ⟨h.1.1,h.1.2.1⟩
  have cg : State.Covers G := ⟨g.1.1,g.1.2.1⟩
  exact ⟨⟨ch,cg,fun xu yv z =>
    ⟨(hs_orbit_entries s h xu yv z).1,(hs_orbit_entries s g yv xu z).1⟩⟩,
    ch,cg,fun xu yv z =>
    ⟨(hs_orbit_entries s h xu yv z).2,(hs_orbit_entries s g yv xu z).2⟩⟩

theorem hs_orbit_exact (s : rax_solution Q e K L) :
    pmv_pair Q H G ↔ LineMotion Q H ∧ LineMotion Q G ∧ dr_pair K H G ∧ dr_pair L H G := by
  constructor
  · exact fun m => ⟨m.1,m.2.1,hs_orbit_tables s m⟩
  rintro ⟨h,g,first,second⟩
  refine ⟨h,g,?_⟩
  intro x y u v xu yv
  rcases (hs_input_faces s).mp s with eq|eq
  · exact fun hit => (eq u v).mpr ((dr_edge first xu yv).mp ((eq x y).mp hit))
  exact fun hit => (eq u v).mpr ((dr_edge second xu yv).mp ((eq x y).mp hit))

/-- One root works on both sides of both whole tables, for all
    placements of the given motion at once. -/
theorem hs_orbit_twice (s : rax_solution Q e K L) (m : pmv_pair Q H G) :
    dr_pair K H G ∧ dr_pair L H G ∧
      ∃ U V, sc_pair Q U V ∧ dr_pair K U V ∧ dr_pair L U V ∧
        (∀ {x y}, H x y → Chain U U x y) ∧ (∀ {x y}, G x y → Chain V V x y) := by
  obtain ⟨h,g⟩ := hs_orbit_tables s m
  obtain ⟨U,V,p,first,second⟩ := hs_orbit_split s m
  obtain ⟨u,v⟩ := hs_orbit_tables s (pmv_of p)
  exact ⟨h,g,U,V,p,u,v,first,second⟩

#print axioms hs_orbit_value
#print axioms hs_orbit_entries
#print axioms hs_orbit_tables
#print axioms hs_orbit_exact
#print axioms hs_orbit_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
