import ReturnOrbitSingle


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- A fourth root of a diagonal produces a positive square root
    regardless of which sign the intermediate point has. -/
theorem ro_heat (r : ReturnsAt K e f o) (cell : K x x d)
    (tt : Times (Links K) e f t t d)
    (keep : ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t)) :
    ∃ w, Temperature.Response K e f x 3 2 w := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have ft := sy_fixed p ab (Temperature.diagonal r cell).1 tt
  obtain ⟨u,uu⟩ := (ro_square r ft.1).mp keep
  apply (ordered_heat_cell r cell).mpr
  rcases script_sign_fixed_root p ab uu ft with st|⟨b,s,sb⟩
  · exact ⟨t,st,tt⟩
  have rb := (norm_square_fixed p sb).1
  obtain ⟨_,bb⟩ := p.product rb rb
  have eq := (ordered_heat_square_sign p ab tt bb).mpr (.inr s)
  exact ⟨b,sb,eq.symm ▸ bb⟩

/-- A positive root is itself a norm. Fixed roots of norms suffice
    for this converse, with no phase assumption. -/
theorem ro_heat_point (r : ReturnsAt K e f o) (roots : FixedRoots (Links K) e f)
    (cell : K x x d) :
    (∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∃ t, Times (Links K) e f t t d ∧
      ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t) := by
  refine ⟨?_,fun ⟨_,tt,keep⟩ => ro_heat r cell tt keep⟩
  intro heat
  obtain ⟨t,st,tt⟩ := (ordered_heat_cell r cell).mp heat
  obtain ⟨w,_,ww⟩ := roots t st
  exact ⟨t,tt,(ro_square r (product_axes tt).1).mpr ⟨w,ww⟩⟩

theorem ro_midpoint (r : ReturnsAt K e f o) (nd : ¬ Origin (Links K) d) :
    Times (Links K) e f t t d ↔
      ∃ M N, sc_pair (Links K) M N ∧ M e t ∧ M t d := by
  have p := r.spine
  constructor
  · intro tt
    have rt := (product_axes tt).1
    rcases rl_one_hit (rl_once_of r) rt with eq|⟨⟨M,N,m,et⟩,_⟩
    · subst t
      have eq := p.incidence.rays.single tt (p.times_zero_left rt)
      exact (nd (eq.symm ▸ p.origin)).elim
    obtain ⟨b,tb⟩ := m.1.1 t
    have eq := p.incidence.rays.single (sc_product p (sc_basic m) et rt tb) tt
    exact ⟨M,N,sc_basic m,et,eq ▸ tb⟩
  rintro ⟨M,N,m,et,td⟩
  exact sc_product p m et (p.parallel_axis (sc_parallel p m) (sc_fixed p m) (.inl rfl) et) td

#print axioms ro_heat
#print axioms ro_heat_point
#print axioms ro_midpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
