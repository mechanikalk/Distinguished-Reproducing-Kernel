import ReturnNormBridge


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg

/-- Common reversal can be tested by the one adaptive mixed
    adjoint reading. The axis is supplied by the recovered chart. -/
theorem nr_read (r : ReturnsAt K e f o) :
    let p := r.spine
    let U := (Ec,Zc p)
    nr_reversal K x ↔ ∃ u, nr_probe_mixed p u U u ∧ u.1.val x := by
  intro p U
  apply (nr_reversal_iff r).trans
  constructor
  · rintro ⟨y,xy,s⟩
    have ax : (polar_code_of x xy.radial).val x := rfl
    refine ⟨(_,Zc p),?_,ax⟩
    apply (nr_probe_single r _).mpr
    apply (ge_samples_iff r _).mpr
    exact ⟨⟨_,(polar_code_star_read p ax).mpr xy,(polar_code_neg_read p ax).mpr s⟩,
      (polar_code_equivalence (Links K) e).refl _⟩
  rintro ⟨u,probe,ax⟩
  obtain ⟨⟨y,ay,ny⟩,_,_⟩ := nr_probe_pin r probe
  exact ⟨y,(polar_code_star_read p ax).mp ay,(polar_code_neg_read p ax).mp ny⟩

/-- The reciprocal requirement follows from a single radial edge
    at an input passing the mixed probe. -/
theorem nr_inverse (r : ReturnsAt K e f o)
    (rev : nr_reversal K x) (ry : Radial (Links K) e y) (edge : Links K x y) :
    Times (Links K) e f x y e := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,xi,s⟩ := (nr_reversal_iff r).mp rev
  obtain ⟨_,yi⟩ := p.product ry xi.1
  obtain ⟨_,yx⟩ := p.product ry xi.radial
  have hit := (pair_hit p (line_pair p ry xi yi)).mp (p.symmetric edge)
  obtain ⟨_,zero,neg⟩ := (anchor_edge p.incidence p.moves anc (product_axis yi)).mp hit
  obtain rfl := p.pin zero
  have eq := op.cancel p.origin (op.commute p.origin (p.left_dist s yx yi (p.times_zero_right ry)))
    (op.commute p.origin neg)
  exact eq ▸ ab yx

theorem nr_observe (r : ReturnsAt K e f o) :
    let Q := Links K
    let U := (Ec,Zc r.spine)
    (∃ D, ordered_products r.spine D) ↔
      ∃ u x y m d, nr_probe_mixed r.spine u U u ∧ u.1.val x ∧
        Q x y ∧ Radial Q e y ∧ Plus Q e f m d x ∧ Plus Q e f y d m ∧
        ¬ Origin Q m ∧ nr_meet K e m := by
  intro Q U
  apply (nr_single r).trans
  constructor
  · rintro ⟨x,y,m,d,hit,inv,mx,ym,nm,meet⟩
    obtain ⟨_,xi⟩ := adjoint_exists r.spine (product_axes inv).1
    have rev := (compact_link r).mpr (r.spine.symmetric ((compact_link r).mp hit))
    have s := PolarThermal.polar_thermal_skew r rev ((geometry r).2.2.1 inv) xi
    obtain ⟨u,probe,ax⟩ := (nr_read r).mp ((nr_reversal_iff r).mpr ⟨_,xi,s⟩)
    exact ⟨u,x,y,m,d,probe,ax,(compact_link r).mp hit,(product_axes inv).2,mx,ym,nm,meet⟩
  rintro ⟨u,x,y,m,d,probe,ax,edge,ry,mx,ym,nm,meet⟩
  exact ⟨x,y,m,d,(compact_link r).mpr edge,
    nr_inverse r ((nr_read r).mpr ⟨u,probe,ax⟩) ry edge,mx,ym,nm,meet⟩

#print axioms nr_read
#print axioms nr_inverse
#print axioms nr_observe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
