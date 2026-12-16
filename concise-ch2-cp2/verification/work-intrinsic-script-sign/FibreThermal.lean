import FibreRadius

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

open Temperature

/-- Agreement of one common positive represented response recovers
    the actual diagonal label. -/
theorem read_equal (r : ReturnsAt K e f o) (hn : 1 ≤ n) (hl : 1 ≤ l)
    (rx : Temperature.Response K e f x n l w) (rz : Temperature.Response K e f z n l w)
    (kx : K x x a) (kz : K z z b) : a=b := by
  have le := norm_refl r.spine (norm_square_fixed r.spine rx.1).1
  exact (Range.same_radius r kx kz).mp ⟨(Range.reversed r hn hl rx rz).mp le,
    (Range.reversed r hn hl rz rx).mp le⟩

/-- A common diagonal for the parameters is enough. No step has
    been assumed to preserve the comparison table. -/
theorem return_scale (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (hn : 1 ≤ n) (hl : 1 ≤ l) (rx : Temperature.Response K e f x n l w) (rz : Temperature.Response K e f z n l w)
    (start : ∃ t, K t t d ∧ TurnExchange (Links K) e f t x y)
    (path : ∀ P : X → Prop, P y → (∀ a b, P a →
      (∃ t, K t t d ∧ TurnExchange (Links K) e f t a b) → P b) → P z) : K e e d := by
  have p := r.spine
  obtain ⟨u,_,kx,_⟩ := Release.rises r x
  obtain ⟨v,_,kz,_⟩ := Release.rises r z
  obtain rfl := read_equal r hn hl rx rz kx kz
  obtain ⟨t,kt,xy⟩ := start
  have unit := return_unit r kt nx kx kz ⟨t,kt,xy⟩ path
  exact Range.copy_entry r kt unit (line_pair p (.inl rfl) (adjoint_unit p) (p.unit_right (.inl rfl)))

/-- At this scale every exchange preserves all ordered comparisons,
    including entries that did not occur anywhere in the path. -/
theorem exact_step (r : ReturnsAt K e f o) (unit : K e e d) (kt : K t t d) (rt : Radial (Links K) e t) :
    let A := TurnExchange (Links K) e f t
    (∀ x, ∃ y, A x y) ∧ ∀ a b c h z, A a b → A c h → (K a c z ↔ K b h z) := by
  intro A
  obtain ⟨p,_,ab,ag⟩ := Release.geometry r
  -- A common diagonal ensures unit norm, but the parameter still
  -- needs to act as a scalar. An exchange witness supplies this.
  obtain ⟨v,adj⟩ := adjoint_exists p rt
  obtain ⟨k,mul⟩ := p.product adj.radial adj.1
  have ee := line_pair p (.inl rfl) (adjoint_unit p) (p.unit_right (.inl rfl))
  obtain rfl := radius_eq r kt unit (line_pair p rt adj mul) ee
  refine ⟨turn_total p rt,?_⟩
  rintro a b c h z ⟨u,au,ub⟩ ⟨v,cv,vh⟩
  refine (exchange_table r au cv z).trans ((ag _ _ _).trans (Iff.trans ?_ (ag _ _ _).symm))
  exact exists_congr fun _ => and_congr
    (exists_congr fun q => and_congr (Cycle.rotate_pair p ab adj mul ub vh q) Iff.rfl) Iff.rfl

theorem transports_heat (r : ReturnsAt K e f o) (unit : K e e d)
    (xy : ∃ t, K t t d ∧ TurnExchange (Links K) e f t x y) :
    Temperature.Response K e f x n l w ↔ Temperature.Response K e f y n l w := by
  obtain ⟨t,kt,h⟩ := xy
  obtain ⟨u,g,sc⟩ := show TurnExchange (Links K) e f t x y from h
  have k := (exact_step r unit kt sc.1).2 x y x y
  constructor
  · rintro ⟨s,a,b,c,ka,u,v,p⟩
    exact ⟨s,a,b,c,(k a h h).mp ka,u,v,p⟩
  rintro ⟨s,a,b,c,ka,u,v,p⟩
  exact ⟨s,a,b,c,(k a h h).mpr ka,u,v,p⟩

/-- The recurrent scale is selected from all diagonal values. The
    starting point and positive temperature need not be specified.
    Finite paths are expressed by their induction principle. -/
theorem thermal_iff (r : ReturnsAt K e f o) (d : X) :
    let step := fun a b => ∃ t, K t t d ∧ TurnExchange (Links K) e f t a b
    (∃ x y z w n l, ¬ Origin (Links K) x ∧ 1 ≤ l ∧ l ≤ n ∧
      Temperature.Response K e f x n l w ∧ Temperature.Response K e f z n l w ∧ step x y ∧
      ∀ P : X → Prop, P y → (∀ a b, P a → step a b → P b) → P z) ↔ K e e d := by
  intro step
  constructor
  · rintro ⟨x,y,z,w,n,l,nx,hl,le,hx,hz,s,path⟩
    exact return_scale r nx (Nat.le_trans hl le) hl hx hz s path
  intro unit
  obtain ⟨y,ey⟩ := turn_total r.spine (t:=e) (.inl rfl) e
  obtain ⟨w,wt,_⟩ := Temperature.weight r e 1
  have resp := (Temperature.represented r).mpr wt
  have s : step e y := ⟨e,unit,ey⟩
  exact ⟨e,y,y,w,1,1,r.spine.unit,Nat.le_refl _,Nat.le_refl _,resp,
    (transports_heat r unit s).mp resp,s,fun _ base _ => base⟩

#print axioms read_equal
#print axioms return_scale
#print axioms exact_step
#print axioms transports_heat
#print axioms thermal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
