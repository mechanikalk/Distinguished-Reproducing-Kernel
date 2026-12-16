import ReturnFibreImprove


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

/-- An equal split is the global minimum. All other paths with that
    score have exactly the same two readings. -/
theorem fr_global (r : ReturnsAt K e f o)
    (ox : ReadS K o x t) (hh : Times (Links K) e f h h t)
    (dbl : Plus (Links K) e f h h j) (sh : SquareValue (Links K) e f h)
    (g : fr_path K e f o x y d) :
    NormBelow (Links K) e f j d ∧ (j=d → ReadS K o y h ∧ ReadS K y x h) := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨v,b,c,xv,oy,yx,bc,sum⟩ := g
  obtain ⟨_,_,only⟩ := fr_read r o x
  obtain rfl := (only v xv).trans (only t ox).symm
  have sb := (fr_interval r oy).1
  have sc := (fr_interval r yx).1
  refine ⟨fr_least p anc ab sb sc sh bc hh sum dbl,?_⟩
  intro eq
  obtain ⟨bh,ch⟩ := (fr_least_eq p anc ab sb sh bc hh sum dbl).mp eq
  exact ⟨bh ▸ oy,ch ▸ yx⟩

/-- Even the weak condition of having no strict improvement forces
    equal legs. Neither a total order nor a completeness axiom is needed. -/
theorem fr_optimum (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t) :
    fr_min K e f o x y ↔
      ∃ h, ReadS K o y h ∧ ReadS K y x h ∧ Times (Links K) e f h h t := by
  have p := r.spine
  constructor
  · rintro ⟨d,⟨v,b,c,xv,oy,yx,bc,sum⟩,best⟩
    obtain ⟨_,_,only⟩ := fr_read r o x
    obtain rfl := (only v xv).trans (only t ox).symm
    rcases axis_split p (product_axes bc).1 (product_axes bc).2 with eq|ne
    · subst c
      exact ⟨b,oy,yx,bc⟩
    obtain ⟨z,j,path,le,lt⟩ := fr_improve r nx xv oy yx bc sum ne
    exact (lt (best z j path le)).elim
  rintro ⟨h,oy,yx,hh⟩
  have rh := (product_axes hh).1
  obtain ⟨j,dbl⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rh rh
  exact ⟨j,⟨t,h,h,ox,oy,yx,hh,dbl⟩,fun _ _ g le => norm_antisymm p le
    (fr_global r ox hh dbl (fr_interval r oy).1 g).1⟩

/-- Every earlier calibrated witness lies at the optimum. -/
theorem fr_from_leg (r : ReturnsAt K e f o) (nx : x≠o) (leg : ca_leg K o x y u) :
    fr_min K e f o x y := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨a,_,hx,_⟩ := form_value p true x x
  obtain ⟨b,_,hy,_⟩ := form_value p true y y
  obtain ⟨t,ox,_⟩ := fr_read r o x
  obtain ⟨h,oy,yx⟩ := leg.2.2
  have bh := (fr_base r hy).mp oy
  have av := (fr_base r hx).mp ox
  have na := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr av) p.unit).1
  have bb := (ca_balance r leg.1 leg.2.1 hx hy).mp leg
  obtain ⟨_,hh⟩ := p.product (product_axes bh).2 (product_axes bh).2
  have eq := p.cancel_right na (ab (product_rectangle p ab bb hh bh bh
    (p.unit_left (.inl rfl)))) (ab av)
  exact (fr_optimum r nx ox).mpr ⟨h,oy,yx,eq ▸ hh⟩

/-- A minimum is attained exactly at endpoints having the thermal response. -/
theorem fr_thermal (r : ReturnsAt K e f o) (nx : x≠o) :
    (∃ y, fr_min K e f o x y) ↔ ∃ w, Temperature.Response K e f x 3 2 w := by
  constructor
  · rintro ⟨y,g⟩
    obtain ⟨p,anc,_⟩ := geometry r
    obtain ⟨a,_,hx,_⟩ := form_value p true x x
    obtain ⟨b,_,hy,_⟩ := form_value p true y y
    obtain ⟨_,ox,_⟩ := fr_read r o x
    obtain ⟨_,oy,_,hh⟩ := (fr_optimum r nx ox).mp g
    have bb := fr_height r hy hx oy ox hh
    obtain ⟨_,pair,sum⟩ := hx
    exact (ordered_heat_point r pair ((p.incidence.projective_plus p.moves _ _ _).mp sum)).mpr
      ⟨b,ca_height p anc hy,bb⟩
  intro heat
  obtain ⟨y,_,leg⟩ := (ca_point r x).mpr heat
  exact ⟨y,fr_from_leg r nx leg⟩

#print axioms fr_global
#print axioms fr_optimum
#print axioms fr_from_leg
#print axioms fr_thermal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
