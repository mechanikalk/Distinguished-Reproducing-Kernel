import ReturnCompletionBase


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

/-- A compact reading at the origin has nonnegative quadrance and a
    strictly positive complementary spread. -/
theorem lub_rad_bounds (s : Start Q e f o) (h : Projective.metric Q e true o x z t) :
    Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormLess Q e z e := by
  have p := s.1.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,nt,_⟩ := compact_ratio p s.from_contact (unit_central (cx_ab s)) xx h
  obtain ⟨sz,st,tz⟩ := norm_compact p s.from_contact (cx_ab s) h
  have az := norm_square_fixed p sz
  have zt := ops.commute p.origin tz
  exact ⟨az,⟨z,sz,ops.commute p.origin (ops.plus_zero az.1 p.origin)⟩,
    lub_lt s ⟨t,st,zt⟩ ((norm_strict p zt).mpr nt)⟩

/-- With t + z = 1 and t positive, n = z/t is again a norm. Choose
    an axial point of norm n. The equation (1+n)t = 1 reconstructs
    the prescribed spread and fixes the complementary quadrance. -/
theorem lub_rad_realize (s : Start Q e f o) (sz : SquareValue Q e f z)
    (st : SquareValue Q e f t) (nt : ¬ Origin Q t) (tz : Plus Q e f t z e) :
    ∃ x, Radial Q e x ∧ Projective.metric Q e true o x z t := by
  have p := s.1.spine
  have ops := Seed.moves p.incidence p.moves
  have rt := (norm_square_fixed p st).1
  obtain ⟨n,rn,tn,_⟩ := p.divide_left rt nt (norm_square_fixed p sz).1
  obtain ⟨x,_,adj,prod⟩ := square_remove p (unit_central (cx_ab s)) st nt tn sz
  have xx := line_pair p adj.radial adj prod
  obtain ⟨d,en⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) rn
  have form : Projective.form Q e true x x d :=
    ⟨n,xx,(p.incidence.projective_plus p.moves _ _ _).mpr en⟩
  obtain ⟨_,dt⟩ := p.product en.1 rt
  have eq := ops.single p.origin (p.right_dist en (p.unit_left rt) (cx_ab s tn) dt) tz
  obtain ⟨q,h⟩ := (base_spread p s.from_contact form).mpr (eq ▸ dt)
  have tq := (norm_compact p s.from_contact (cx_ab s) h).2.2
  exact ⟨x,adj.radial,ops.cancel p.origin tq tz ▸ h⟩

theorem lub_rad_axis (s : Start Q e f o)
    (lo : NormBelow Q e f o z) (hi : NormLess Q e z e) :
    ∃ x, Radial Q e x ∧ Projective.quadrance Q e true o x z := by
  have p := s.1.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨a,sa,oa⟩ := lo
  have eq := ops.single p.origin
    (ops.commute p.origin (ops.plus_zero (norm_square_fixed p sa).1 p.origin)) oa
  obtain ⟨t,st,zt⟩ := lub_le s hi
  obtain ⟨x,rx,h⟩ := lub_rad_realize s (eq ▸ sa) st
    ((norm_strict p zt).mp hi.2) (ops.commute p.origin zt)
  exact ⟨x,rx,t,h⟩

/-- Compact quadrances from the marked origin fill the half-open
    interval [0,1) of the self-adjoint line. -/
theorem lub_radial (s : Start Q e f o) :
    (∃ x, Projective.quadrance Q e true o x z) ↔
      Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormLess Q e z e := by
  constructor
  · rintro ⟨_,_,h⟩
    exact lub_rad_bounds s h
  rintro ⟨_,lo,hi⟩
  obtain ⟨x,_,hx⟩ := lub_rad_axis s lo hi
  exact ⟨x,hx⟩

#print axioms lub_rad_bounds
#print axioms lub_rad_realize
#print axioms lub_rad_axis
#print axioms lub_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
