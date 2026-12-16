import SymEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A finite bound on the reciprocal of a nonzero displacement supplies a
   positive test radius that the two endpoints cannot share. -/
theorem inverse_gap (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f j)
    (bounded : ∀ a, Radial Q e a → Continuity.Finite Q e f a)
    (rx : Radial Q e x) (ry : Radial Q e y) (ne : x ≠ y) :
    ∃ a, Positive Q e a ∧ ∀ u, Ball Q e u x a → Ball Q e u y a → False := by
  obtain ⟨d,add⟩ := m.panel.moves.solve p.origin rx ry
  have rd := ((m.panel.plus_iff _ _ _).mpr add).2.1
  obtain ⟨q,rq,_,_,qd,_⟩ := p.two_sided_inverse rd ((norm_strict p add).mp ne)
  obtain ⟨_,pb,bq⟩ := bounded q rq
  obtain ⟨_,ph,h2⟩ := pos_half m (pos_unit m)
  obtain ⟨_,pr,br⟩ := pos_div m pb ph
  obtain ⟨_,pa,chain⟩ := close_chain m rx pr
  refine ⟨_,pa,?_⟩
  intro u ux uy
  have gap := ball_to m pr add (chain ux uy)
  have unit : NormGraph Q e f e e :=
    ⟨_,adjoint_conjugate p anc (adjoint_unit p),p.unit_left (.inl rfl)⟩
  have eh := norm_bound_le p anc unit (bound_mul m bq gap qd br)
  have he := norm_pos_step p anc m ph h2
  exact he.2 (norm_antisymm p ((norm_test p anc _ _).mp he.1) eh)

/- A single positive separation of a stopped run from its live endpoint
   gives an index of a positive bit by comparing the two finite tails. -/
theorem stopped_witness (h : Three Q e f i) {A : Nat → X} {bits : Nat → Bool}
    (live : PointTends Q e f i A x)
    (stopped : PointTends Q e f i (fun n => A (stopAt bits n)) y)
    (gap : ∃ a, Positive Q e a ∧ ∀ u, Ball Q e u x a → Ball Q e u y a → False) :
    ∃ n, bits n = true := by
  obtain ⟨_,pa,g⟩ := gap
  obtain ⟨c,pc,enc⟩ := (Flow.positive_code h _).mp pa
  obtain ⟨n,tail⟩ := live c pc
  obtain ⟨m,frozen⟩ := stopped c pc
  have ord := Basis.order_iff (Basis.basic_of_three h)
  rcases stop_cases bits (n+m) with same|yes
  · have v := (Flow.ball_iff h enc (A (stopAt bits (n+m))) y).mpr
      (frozen (n+m) ((ord _ _).mpr (Nat.le_add_left m n)))
    rw [same] at v
    exact False.elim (g _ ((Flow.ball_iff h enc _ _).mpr
      (tail (n+m) ((ord _ _).mpr (Nat.le_add_right n m)))) v)
  exact ⟨_,yes⟩

theorem bounded_lpo (h : Three Q e f i) (sw : Sweep Q e)
    (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f j)
    (bounded : ∀ a, Radial Q e a → Continuity.Finite Q e f a)
    (bits : Nat → Bool) : (∀ n, bits n = false) ∨ ∃ n, bits n = true := by
  obtain ⟨_,_,num,nx⟩ := third_norm h sw
  obtain ⟨x,A,live,_,apart⟩ := live_nonsample h num nx
  obtain ⟨y,run,ry,eq,_⟩ := stopped_reading h live apart bits
  have rx := (rapid_separation h live live.2).1
  rcases axis_decision p ry rx with same|diff
  · exact .inl (eq.mp same)
  exact .inr (stopped_witness h live.2 run.2 (inverse_gap p anc m bounded rx ry (Ne.symm diff)))

#print axioms inverse_gap
#print axioms stopped_witness
#print axioms bounded_lpo


theorem cone_witness (d : DualTests Q e f o) (sx : SquareValue Q e f x) :
    let p := d.1.geometry.spine
    ∃ w, Radial (FlagPlane Q e f) (east p) w ∧
      (Continuity.Finite (FlagPlane Q e f) (east p) (north p) w →
        ∃ t, Positive Q e t ∧ NormBelow Q e f x t) := by
  intro p
  have lft := flag_lift p
  have fp := flag_spine p
  have anc := (flag_tests d).1.geometry.anchor
  obtain ⟨v,rfl⟩ := lft.onto x
  obtain ⟨u,w,ad,mul⟩ := sx
  obtain ⟨a,rfl⟩ := lft.onto u
  obtain ⟨b,rfl⟩ := lft.onto w
  have ax := (lft.adjoint p (a:=east p) (b:=north p) rfl rfl).mpr ad
  have nw : NormGraph (FlagPlane Q e f) (east p) (north p) b v :=
    ⟨a,adjoint_conjugate fp anc (ax.reverse fp),(lft.times p rfl rfl).mpr mul⟩
  refine ⟨b,ax.1,?_⟩
  rintro ⟨c,pc,bc⟩
  obtain ⟨z,⟨_,_,star,prod⟩,add⟩ := norm_bound_le fp anc nw bc
  exact ⟨_,(lift_positive_iff lft p (ae:=east p) rfl c).mp pc,z.point,
    ⟨_,_,(lft.adjoint p rfl rfl).mp star,(lft.times p rfl rfl).mp prod⟩,
    (lft.plus p rfl rfl).mp add⟩

/- This uses only the row clause. Coverage need not supply a direct
   observation of a scalar if its incident partner is observed. -/
theorem row_cover (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) :
    Continuity.Cover (FlagPlane (Links (Entries F)) e f) (east r.spine) := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have axis := (SymmetryTest.axis_iff F r).mp s
  apply (meets_cover d).mp
  intro x y rx ry xy
  obtain ⟨U,a,h,pair,one⟩ := axis x y rx ry ((zero_cell F r x y).mpr xy)
  have run := (axis_run d).mp ((trace_iff d).mp ((readout_iff F r).mp h))
  have live := (one a).mpr rfl
  rcases pair with rfl|rfl
  · exact .inl ⟨U,run,(unit_at r rx (fun z => z y xy)).mp live⟩
  exact .inr ⟨U,run,(unit_at r ry (fun z => z x (p.symmetric xy))).mp live⟩

theorem row_bounds (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) :
    let P := Links (Entries F)
    ∀ x, SquareValue P e f x → SymmetryTest.Fixed (Entries F) x ∧
      ¬ ¬ ∃ t, Positive P e t ∧ NormBelow P e f x t := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have axis := (SymmetryTest.axis_iff F r).mp s
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (axis_roots F r axis).2)
  have cov := row_cover F r s
  have ft := flag_tests d
  have m := twin_mobile ft (flag_twin d)
  have nn := (no_huge_iff_separated (flag_spine p) ft.1.geometry.anchor m
    (norm_recover ft (flag_twin d) cov).2.1.1).mpr sep
  intro P x sx
  obtain ⟨w,rw,get⟩ := cone_witness d sx
  exact ⟨(SymmetryTest.fixed_iff F r axis x).mpr (norm_square_fixed p sx),
    fun bad => nn w rw (fun b => bad (get b))⟩

#print axioms cone_witness
#print axioms row_cover
#print axioms row_bounds
/- Bounding the positive cone by positive rational ratios is equivalent
   to bounding every flag on the scalar line. The cone consists of
   squared norms and hence lies in the invariant part of the table. -/
theorem flag_bound_iff (d : DualTests Q e f o) :
    let p := d.1.geometry.spine
    (∀ x, SquareValue Q e f x → ∃ t, Positive Q e t ∧ NormBelow Q e f x t) ↔
    (∀ u, Radial (FlagPlane Q e f) (east p) u →
      Continuity.Finite (FlagPlane Q e f) (east p) (north p) u) := by
  intro p
  have lft := flag_lift p
  have fp := flag_spine p
  have anc := (flag_tests d).1.geometry.anchor
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have pos := lift_positive_iff lft p (ae:=east p) rfl
  have sq (x : Flag Q e f) : SquareValue (FlagPlane Q e f) (east p) (north p) x ↔
      SquareValue Q e f x.point :=
    lft.witness fun _ => lft.witness fun _ =>
      and_congr (lft.adjoint p rfl rfl) (lft.times p rfl rfl)
  have le (x y : Flag Q e f) : NormBelow (FlagPlane Q e f) (east p) (north p) x y ↔
      NormBelow Q e f x.point y.point :=
    lft.witness fun z => and_congr (sq z) (lft.plus p rfl rfl)
  constructor
  · intro bounded u ru
    obtain ⟨x,nx⟩ := Basis.norm_axis m.panel ru
    obtain ⟨t,pt,xt⟩ := bounded x.point ((sq x).mp (norm_represented fp anc ⟨_,nx⟩))
    obtain ⟨a,rfl⟩ := lft.onto t
    exact ⟨a,(pos a).mpr pt,bound_of_norm_le fp anc nx ((le x a).mpr xt)⟩
  intro bounded x sx
  obtain ⟨w,rw,get⟩ := cone_witness d sx
  exact get (bounded w rw)

theorem symmetry_lpo (F : X → X → X) (s : SymmetryTest.Test F e f o)
    (bounded : ∀ x, SymmetryTest.Fixed (Entries F) x → SquareValue (Links (Entries F)) e f x →
      ∃ t, Positive (Links (Entries F)) e t ∧ NormBelow (Links (Entries F)) e f x t)
    (bits : Nat → Bool) : (∀ n, bits n = false) ∨ ∃ n, bits n = true := by
  have r := (ReflectionTest.local_iff F).mp s.1
  have d := r.source.diagonal.tests
  have axis := (SymmetryTest.axis_iff F r).mp s.2.2
  have finite := (flag_bound_iff d).mp fun x sx =>
    bounded x ((SymmetryTest.fixed_iff F r axis x).mpr (norm_square_fixed r.spine sx)) sx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,w,_,⟨_,_,g⟩,_⟩ := select_symmetry F s
  exact bounded_lpo g.1 (realized_sweep w g) (flag_spine r.spine)
    (flag_tests d).1.geometry.anchor (twin_mobile (flag_tests d) (flag_twin d)) finite bits

#print axioms flag_bound_iff
#print axioms symmetry_lpo
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
