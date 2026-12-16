import ReturnPolarityOps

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


/-- Postcompose a dilation with the opposite. Restrict the image
    to the given ray to keep a radial name even when rows repeat. -/
theorem po_scale_neg (g : gr_base Q e o M) (s : ProjectiveScale Q a x y z) :
    ∃ u v, po_neg Q o x u ∧ po_neg Q o z v ∧ ProjectiveScale Q a u y v := by
  obtain ⟨rx,T,w,d,ax,yw,row⟩ := s
  have p := po_opposite g
  have m := (po_neg_parallel g).1
  let U := fun j k => Radial Q j k ∧ ∃ l, T j l ∧ po_neg Q o l k
  have h : Dilation Q U := by
    refine ⟨?_,fun hit => hit.1,?_⟩
    · intro j
      obtain ⟨l,jl⟩ := d.total j
      obtain ⟨k,lk,rk⟩ := po_radial g p (d.ray jl)
      exact ⟨k,rk,l,jl,lk⟩
    rintro k _ _ _ _ nk same ⟨_,_,jl,lu⟩ ⟨_,_,ir,rv⟩
    exact (m.compare nk lu rv).mp (d.compatible nk same jl ir)
  obtain ⟨u,xu,ru⟩ := po_radial g p rx
  obtain ⟨b,wb,rb⟩ := po_radial g p (d.ray yw)
  obtain ⟨v,zv⟩ := m.total z
  exact ⟨u,v,xu,zv,ru,U,b,h,⟨ru,x,ax,xu⟩,⟨rb,w,yw,wb⟩,
    dc_parallel_row g.1 m wb zv row⟩

/-- Both columns in the defining test move together. Every test is
    recovered in the reverse direction by the same operation. -/
theorem po_pairing (g : gr_base Q e o M) :
    Projective.pairing (po_flip Q o) a x y z ↔ Projective.pairing Q a x y z := by
  have p := po_opposite g
  apply and_congr (po_ray g p)
  constructor
  · intro h b c s
    obtain ⟨u,v,bu,cv,t⟩ := po_scale_neg g s
    exact (po_read g p (p.2 bu)).symm.trans
      ((h u v ((po_scale g).mpr t)).trans (po_read g p (p.2 cv)))
  intro h b c s
  obtain ⟨u,v,bu,cv,t⟩ := po_scale_neg g ((po_scale g).mp s)
  exact (po_read g p bu).trans ((h u v t).trans (po_read g p cv).symm)

theorem po_form (g : gr_base Q e o M) (sign : Bool) :
    Projective.form (po_flip Q o) a sign x y z ↔ Projective.form Q a sign x y z := by
  refine exists_congr fun b => and_congr (po_pairing g) ?_
  cases sign
  · exact po_minus g
  · exact po_plus g

theorem po_domain (g : gr_base Q e o M) (sign : Bool) :
    Projective.domain (po_flip Q o) a sign x y ↔ Projective.domain Q a sign x y :=
  exists_congr fun _ => and_congr (exists_congr fun _ => and_congr (po_form g sign)
    (exists_congr fun _ => and_congr (po_form g sign) (po_times g)))
    (not_congr (po_org g (po_opposite g)))

/-- The compact and reciprocal comparisons agree on every entry,
    including the algebraic value at a pole. -/
theorem po_dual (g : gr_base Q e o M) (sign : Bool) :
    Agree (Dual (po_flip Q o) a sign) (Dual Q a sign) := by
  intro x y z
  have cube {b c : X} : Cube (po_flip Q o) a b c ↔ Cube Q a b c :=
    exists_congr fun _ => and_congr (po_times g) (po_times g)
  refine exists_congr fun _ => and_congr (po_form g sign) ?_
  cases sign
  · have p := po_opposite g
    exact exists_congr fun _ => and_congr cube
      (or_congr (and_congr (po_org g p) (po_org g p)) (po_inverse g))
  · exact cube

/-- Projective measurement using both orders of the signed form
    is unchanged. This calculation requires no calibrated unit. -/
theorem po_measure (g : gr_base Q e o M) (sign : Bool) :
    Measure (po_flip Q o) a sign x y z t ↔ Measure Q a sign x y z t :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
  and_congr (po_form g sign) (and_congr (po_form g sign) (and_congr (po_times g)
    (and_congr (not_congr (po_org g (po_opposite g)))
    (and_congr (po_form g sign) (and_congr (po_form g sign) (and_congr (po_times g)
    (and_congr (po_times g) (po_plus g))))))))

/-- At a calibrated mark the reversed table reads the metric of
    the original chart directly, for either sign. -/
theorem po_metric (h : gr_return Q e o M) (sign : Bool) :
    Measure (po_flip Q o) e sign x y z t ↔ Projective.metric Q e sign x y z t := by
  obtain ⟨g,c⟩ := ex_reconstruct (gr_exact.mp h)
  exact (po_measure h.1 sign).trans (ir_measure_direct g c sign x y z t)

theorem po_quadrance (h : gr_return Q e o M) (sign : Bool) :
    Agree (Distance (po_flip Q o) e sign) (Projective.quadrance Q e sign) :=
  fun _ _ _ => exists_congr fun _ => po_metric h sign

theorem po_spread (h : gr_return Q e o M) (sign : Bool) :
    Agree (Angle (po_flip Q o) e sign) (Projective.spread Q e sign) :=
  fun _ _ _ => exists_congr fun _ => po_metric h sign

/-- The incidence test for star is sensitive to the column sign.
    With a radial opposite for the input, it reads the original star. -/
theorem po_star_neg (g : gr_base Q e o M) (rx : Radial Q a x)
    (xu : po_neg Q o x u) (ru : Radial Q a u) :
    Projective.star (po_flip Q o) a x y ↔ Projective.star Q a u y := by
  have p := po_opposite g
  have v (w : X) : (∃ c, Projective.times (po_flip Q o) a w y c ∧
      Projective.opposite (po_flip Q o) a a c) ↔
      ∃ c, Projective.times Q a w y c ∧ Projective.opposite Q a a c :=
    exists_congr fun _ => and_congr (po_times g) (po_projective_opposite g)
  constructor
  · rintro ⟨_,ry,h⟩
    exact ⟨ru,(po_ray g p).mp ry,fun w rw => (po_read g p xu).symm.trans
      ((h w ((po_ray g p).mpr rw)).trans (v w))⟩
  rintro ⟨_,ry,h⟩
  exact ⟨(po_ray g p).mpr rx,(po_ray g p).mpr ry,fun w rw => (po_read g p xu).trans
    ((h w ((po_ray g p).mp rw)).trans (v w).symm)⟩

theorem po_kernel (g : gr_base Q e o M) (sign : Bool) :
    Agree (Projective.kernel (po_flip Q o) a sign) (Projective.kernel Q a sign) := by
  intro x y z
  refine exists_congr fun _ => and_congr (po_form g sign) ?_
  cases sign
  · have p := po_opposite g
    exact exists_congr fun _ => and_congr (po_power g 3)
      (or_congr (and_congr (po_org g p) (po_org g p)) (po_inverse g))
  · exact po_power g 3

#print axioms po_scale_neg
#print axioms po_pairing
#print axioms po_form
#print axioms po_domain
#print axioms po_dual
#print axioms po_measure
#print axioms po_metric
#print axioms po_quadrance
#print axioms po_spread
#print axioms po_star_neg
#print axioms po_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
