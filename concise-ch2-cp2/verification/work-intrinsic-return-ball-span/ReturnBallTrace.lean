import ReturnProdLine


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



/-- The difference of squared norms of t and v, where v+1=t, is
    exactly the gap between the trace of t and the unit. Each gap
    is represented by the same sum v+u, with u the adjoint of t. -/
theorem bs_trace_gap (s : Start Q e f o) (ve : Plus Q e f v e t)
    (ad : Adjoint Q e f t u) (vw' : Adjoint Q e f v w)
    (vw : Times Q e f v w j) (tu : Times Q e f t u k)
    (tr : Plus Q e f t u b) : NormLess Q e j k ↔ NormLess Q e e b := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨_,we⟩ := g.sum_exists p.origin vw'.1 (adjoint_unit p).1
  have wu : Plus Q e f w e u := adjoint_unique p (vw'.add p (adjoint_unit p) ve we) ad ▸ we
  obtain ⟨_,vu⟩ := p.product vw'.radial ad.1
  have jv := p.left_dist wu vw (p.unit_right vw'.radial) vu
  have sum := p.right_dist ve vu (p.unit_left ad.1) tu
  obtain ⟨_,gap⟩ := g.sum_exists p.origin vw'.radial ad.1
  have jk := add_chain p jv gap sum
  have eb := add_chain p (g.commute p.origin ve) gap tr
  exact (lub_add_shift s (g.plus_zero (product_axis vw) p.origin) jk).trans
    (lub_add_shift s (g.plus_zero (adjoint_unit p).1 p.origin) eb).symm

/-- From (1-z)t=1 we have v=zt and v+1=t. Multiplying the ball
    inequality by the positive norm of t changes it to N(v)<N(t). -/
theorem bs_trace_line (s : Start Q e f o) (zh : Plus Q e f z a e)
    (inv : Times Q e f a t e) (ad : Adjoint Q e f t u) (tr : Plus Q e f t u b) :
    UnitInterior Q z ↔ NormLess Q e e b := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr zh).1
  obtain ⟨c,zc⟩ := adjoint_exists p rz
  obtain ⟨n,nn⟩ := p.product rz zc.1
  obtain ⟨v,zt⟩ := p.product rz ad.radial
  have ve := p.right_dist zh zt inv (p.unit_left ad.radial)
  obtain ⟨w,uc⟩ := p.product ad.1 zc.1
  have vw' := zc.product p ad zt uc
  obtain ⟨j,vw⟩ := p.product (product_axis zt) (product_axis uc)
  obtain ⟨k,tu⟩ := p.product ad.radial ad.1
  have sk : SquareValue Q e f k := ⟨t,u,ad,tu⟩
  have nt := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr inv) p.unit).2
  have nk := p.product_nonzero nt (ad.live p nt) tu
  have kn := product_rectangle p ab tu nn (ab zt) uc vw
  apply (unit_less p s.from_contact (line_pair p rz zc nn)).trans
  have ne : NormBelow Q e f n e ∧ n ≠ e ↔ NormLess Q e n e :=
    ⟨fun q => lub_lt s q.1 q.2,fun q => ⟨lub_le s q,q.2⟩⟩
  exact ne.trans ((mc_root_scale s sk nk kn (p.unit_right (product_axis tu))).symm.trans
    (bs_trace_gap s ve ad vw' vw tu tr))

theorem bs_trace (_h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (_r : ReturnsAt K e f o) (zh : Plus (Links K) e f z a e)
    (inv : Times (Links K) e f a t e) (ad : Adjoint (Links K) e f t u)
    (tr : Plus (Links K) e f t u b) : UnitInterior (Links K) z ↔ NormLess (Links K) e e b :=
  bs_trace_line s zh inv ad tr

#print axioms bs_trace_gap
#print axioms bs_trace_line
#print axioms bs_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
