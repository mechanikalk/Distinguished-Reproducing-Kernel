import ReturnGeneratedRationalRaw


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4500000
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


open Concise.FieldModel

open NativeIncidencePlane (Numeral)
open PencilMoves (cancel_factor)

variable {α β γ : Nat} {u₀ v₀ : Rational.Diff} {r₀ s₀ : Rational.Raw}

/-- Taking the adjoint preserves the equation b + dx = a: the three
    numeral coefficients are all fixed and multiplication commutes. -/
theorem ge_rat_raw_fixed (s : Start Q e f o) (hx : ge_rat_raw Q e f r₀ x) :
    Adjoint Q e f x x := by
  have p := s.1.spine
  have m := Seed.moves p.incidence p.moves
  have ab : Abelian Q e f := (commute_abelian p).mp s.2.1
  obtain ⟨d,n,hd,⟨a,b,ha,hb,sum⟩,dx⟩ := hx
  have nz := (Temperature.index_positive p s.from_contact hd r₀.pos).2
  obtain ⟨y,xy⟩ := adjoint_exists p (product_axes dx).2
  obtain ⟨t,dy⟩ := p.product (numeral_radial hd) xy.1
  have nt := (ge_rat_num_fixed p hd).product p xy dx (ab dy)
  obtain ⟨_,bt⟩ := m.sum_exists p.origin (numeral_radial hb) (product_axis dy)
  have eq := adjoint_unique p ((ge_rat_num_fixed p hb).add p nt sum bt) (ge_rat_num_fixed p ha)
  have ty := m.cancel p.origin (eq ▸ bt) sum
  exact cancel_factor p.incidence.rays nz (ty ▸ dy) dx ▸ xy

/-- On nonnegative fractions the numerator is the difference of
    ordered marks. The denominator and its inverse are norm values. -/
theorem ge_rat_raw_order (s : Start Q e f o) (hx : ge_rat_raw Q e f r₀ x)
    (nn : r₀.num.nn) : SquareValue Q e f x := by
  have p := s.1.spine
  have cen : NormsCentral Q e f := unit_central ((commute_abelian p).mp s.2.1)
  obtain ⟨d,n,hd,⟨a,b,ha,hb,sum⟩,dx⟩ := hx
  obtain ⟨_,sq,add⟩ := Temperature.index_le p s.from_contact hb ha nn
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin add sum
  obtain ⟨sd,nz⟩ := Temperature.index_positive p s.from_contact hd r₀.pos
  obtain ⟨_,_,_,di,id',_⟩ := p.two_sided_inverse (numeral_radial hd) nz
  exact square_product p cen (square_inverse p cen sd di) sq (p.inverse_undo id' dx)

/-- An image can be witnessed using any raw representative. -/
def ge_rat_image (Q : X → X → Prop) (e f : X) (q : Rational.Q) (x : X) : Prop :=
  ∃ r₀, Rational.pack r₀ = q ∧ ge_rat_raw Q e f r₀ x

theorem ge_rat_image_single (s : Start Q e f o) {q : Rational.Q}
    (hx : ge_rat_image Q e f q x) (hy : ge_rat_image Q e f q y) : x=y := by
  obtain ⟨_,a,u⟩ := hx
  obtain ⟨_,b,v⟩ := hy
  exact ge_rat_raw_equal s u v ((Rational.pack_eq _ _).mp (a.trans b.symm))

theorem ge_rat_map (s : Start Q e f o) : ge_map Q e f o (ge_rat_image Q e f) := by
  have p := s.1.spine
  have m := Seed.moves p.incidence p.moves
  have ab : Abelian Q e f := (commute_abelian p).mp s.2.1
  have re : Radial Q e e := .inl rfl
  have oe := m.commute p.origin (m.plus_zero re p.origin)
  have one : Numeral Q e f 1 e := ⟨o,p.origin,oe⟩
  refine ⟨?_,fun hx hy => ge_rat_image_single s hx hy,?_,?_,?_,?_,?_⟩
  · intro q
    obtain ⟨x,hx⟩ := ge_rat_raw_total s (Rational.unpack q)
    exact ⟨x,_,Rational.pack_unpack q,hx⟩
  · rintro _ _ ⟨_,_,hx⟩
    exact ge_rat_raw_fixed s hx
  · exact ⟨Rational.Raw.zero,rfl,e,o,one,
      ⟨o,o,p.origin,p.origin,m.plus_zero (zero_axis p.origin) p.origin⟩,p.unit_left (zero_axis p.origin)⟩
  · exact ⟨Rational.Raw.one,rfl,e,e,one,⟨e,o,one,p.origin,oe⟩,p.unit_left re⟩
  · rintro _ _ x y z ⟨r₀,rfl,hx⟩ ⟨s₀,rfl,hy⟩ hz
    obtain ⟨_,add⟩ := m.sum_exists p.origin (ge_rat_raw_axis hx) (ge_rat_raw_axis hy)
    have same := ge_rat_image_single s
      ⟨_,(Rational.plus_pack r₀ s₀).symm,ge_rat_raw_sum p ab hx hy add⟩ hz
    exact same ▸ add
  · rintro _ _ x y z ⟨r₀,rfl,hx⟩ ⟨s₀,rfl,hy⟩ hz
    obtain ⟨_,mul⟩ := p.product (ge_rat_raw_axis hx) (ge_rat_raw_axis hy)
    have same := ge_rat_image_single s
      ⟨_,(Rational.times_pack r₀ s₀).symm,ge_rat_raw_product p ab hx hy mul⟩ hz
    exact same ▸ mul

/-- Every start frame interprets the rational field on its fixed line.
    Every existence claim is relational, so no choice of point coordinates
    is required, even when the ambient type lacks decidable equality. -/
theorem ge_rational (s : Start Q e f o) :
    ∃ P : Rational.Q → X → Prop, ge_ordered Q e f o P := by
  refine ⟨ge_rat_image Q e f,ge_rat_map s,?_⟩
  rintro _ _ ⟨r₀,rfl,hx⟩ pos
  exact ge_rat_raw_order s hx (Rational.Raw.nn_congr
    (Rational.unpack_pack r₀) pos)

#print axioms ge_rat_raw_fixed
#print axioms ge_rat_raw_order
#print axioms ge_rat_image
#print axioms ge_rat_image_single
#print axioms ge_rat_map
#print axioms ge_rational
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
