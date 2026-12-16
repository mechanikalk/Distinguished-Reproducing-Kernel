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

/-- The upper-bound property restricted to the half-open unit interval.
    The supremum is permitted to be the missing endpoint. -/
def lub_interval (Q : X → X → Prop) (e f o : X) :=
  ∀ U : X → Prop, (∀ x, U x → Adjoint Q e f x x ∧ NormBelow Q e f o x ∧ NormLess Q e x e) →
    (∃ x, U x) → ∃ a, lub_upper Q e f U a ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f a b

/-- The affine coordinate y corresponds to x when x = a + d*y. -/
def lub_int_coord (Q : X → X → Prop) (e f a d x y : X) :=
  ∃ w, Times Q e f d y w ∧ Plus Q e f a w x

theorem lub_int_compare (s : Start Q e f o) (sd : SquareValue Q e f d)
    (nd : ¬ Origin Q d) (i : lub_int_coord Q e f a d x u) (j : lub_int_coord Q e f a d y v) :
    NormBelow Q e f x y ↔ NormBelow Q e f u v := by
  obtain ⟨_,du,ax⟩ := i
  obtain ⟨_,dv,ay⟩ := j
  have p := s.1.spine
  exact (norm_add_iff p ax ay).trans (norm_mul_iff p (unit_central (cx_ab s)) sd nd du dv)

theorem lub_int_normalize (s : Start Q e f o) (aa : Adjoint Q e f a a)
    (sd : SquareValue Q e f d) (nd : ¬ Origin Q d) (ax : Adjoint Q e f x x) :
    ∃ y, Adjoint Q e f y y ∧ lub_int_coord Q e f a d x y := by
  have p := s.1.spine
  have ad := norm_square_fixed p sd
  obtain ⟨w,aw⟩ := (Seed.moves p.incidence p.moves).solve p.origin aa.1 ax.1
  have fw := norm_fixed_gap p aa ax aw
  obtain ⟨y,_,dy,_⟩ := p.divide_left ad.1 nd fw.1
  exact ⟨y,nr_fixed_div p (cx_ab s) ad fw nd dy,w,dy,aw⟩

theorem lub_int_restore (s : Start Q e f o) (aa : Adjoint Q e f a a)
    (sd : SquareValue Q e f d) (ay : Adjoint Q e f y y) :
    ∃ x, Adjoint Q e f x x ∧ lub_int_coord Q e f a d x y := by
  have p := s.1.spine
  have ad := norm_square_fixed p sd
  obtain ⟨w,dy⟩ := p.product ad.1 ay.1
  have fw := ad.product p ay dy (cx_ab s dy)
  obtain ⟨x,aw⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin aa.1 fw.1
  exact ⟨x,aa.add p fw aw aw,w,dy,aw⟩

/-- Center the interval at a witnessed member a and send b+1 to the
    right endpoint. The width d is positive even if b = a. -/
theorem lub_int_window (s : Start Q e f o) (aa : Adjoint Q e f a a)
    (ab : Adjoint Q e f b b) (le : NormBelow Q e f a b) :
    ∃ d z, SquareValue Q e f d ∧ ¬ Origin Q d ∧ NormLess Q e b z ∧
      lub_int_coord Q e f a d a o ∧ lub_int_coord Q e f a d z e := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have se : SquareValue Q e f e := ⟨e,e,adjoint_unit p,p.unit_right re⟩
  obtain ⟨w,sw,aw⟩ := id le
  obtain ⟨d,we⟩ := g.sum_exists p.origin (norm_square_fixed p sw).1 re
  obtain ⟨z,be⟩ := g.sum_exists p.origin ab.1 re
  have bz := lub_lt s (show NormBelow Q e f b z from ⟨e,se,be⟩)
    ((norm_strict p be).mpr p.unit)
  have sd := square_sum p s.from_contact sw se we
  have az := add_chain p aw we be
  have nd : ¬ Origin Q d := by
    intro zero
    have eq := (norm_equal p az).mpr zero
    exact lub_absurd s bz (eq ▸ le)
  exact ⟨d,z,sd,nd,bz,⟨o,p.times_zero_right we.1,g.plus_zero aa.1 p.origin⟩,
    d,p.unit_right we.1,az⟩

theorem lub_int_bounds (s : Start Q e f o) (sd : SquareValue Q e f d)
    (nd : ¬ Origin Q d) (bz : NormLess Q e b z)
    (ao : lub_int_coord Q e f a d a o) (ze : lub_int_coord Q e f a d z e)
    (xy : lub_int_coord Q e f a d x y) (ax : NormBelow Q e f a x)
    (xb : NormBelow Q e f x b) : NormBelow Q e f o y ∧ NormLess Q e y e := by
  have p := s.1.spine
  have cmp := lub_int_compare s sd nd xy ze
  have xz := norm_trans p s.from_contact xb (lub_le s bz)
  refine ⟨(lub_int_compare s sd nd ao xy).mp ax,lub_lt s (cmp.mp xz) ?_⟩
  intro eq
  have ey : NormBelow Q e f e y := eq.symm ▸ norm_refl p (show Radial Q e e from .inl rfl)
  exact lub_absurd s bz (norm_trans p s.from_contact ((lub_int_compare s sd nd ze xy).mpr ey) xb)

/-- Drop elements below one witnessed member of U. The remaining
    elements have the same upper bounds and admit coordinates in [0,1).
    Transport their least upper bound back to the original line. -/
theorem lub_int_complete (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_interval Q e f o) : lub_complete Q e f := by
  rintro U fixed ⟨a,ua⟩ ⟨b,fb,upper⟩
  have p := s.1.spine
  have fa := fixed a ua
  obtain ⟨d,z,sd,nd,bz,ao,ze⟩ := lub_int_window s fa fb (upper a ua)
  let V := fun y => Adjoint Q e f y y ∧
    ∃ x, U x ∧ NormBelow Q e f a x ∧ lub_int_coord Q e f a d x y
  have bounds : ∀ y, V y →
      Adjoint Q e f y y ∧ NormBelow Q e f o y ∧ NormLess Q e y e := by
    rintro y ⟨fy,x,ux,ax,xy⟩
    exact ⟨fy,lub_int_bounds s sd nd bz ao ze xy ax (upper x ux)⟩
  have vo : V o := ⟨adjoint_zero p,a,ua,norm_refl p fa.1,ao⟩
  obtain ⟨v,hv,least⟩ := c V bounds ⟨o,vo⟩
  obtain ⟨w,fw,wv⟩ := lub_int_restore s fa sd hv.1
  have aw := (lub_int_compare s sd nd ao wv).mpr (hv.2 o vo)
  refine ⟨w,⟨fw,?_⟩,?_⟩
  · intro x ux
    have fx := fixed x ux
    rcases lub_total h s fx fa with xa|ax
    · exact norm_trans p s.from_contact xa aw
    obtain ⟨y,fy,xy⟩ := lub_int_normalize s fa sd nd fx
    exact (lub_int_compare s sd nd xy wv).mpr (hv.2 y ⟨fy,x,ux,ax,xy⟩)
  rintro t ⟨ft,ut⟩
  obtain ⟨r,fr,tr⟩ := lub_int_normalize s fa sd nd ft
  refine (lub_int_compare s sd nd wv tr).mpr (least r ⟨fr,?_⟩)
  rintro y ⟨_,x,ux,_,xy⟩
  exact (lub_int_compare s sd nd xy tr).mp (ut x ux)

theorem lub_interval_iff (h : rf_law Q e o) (s : Start Q e f o) :
    lub_complete Q e f ↔ lub_interval Q e f o := by
  refine ⟨?_,lub_int_complete h s⟩
  intro c U bounds pop
  exact c U (fun x hx => (bounds x hx).1) pop
    ⟨e,adjoint_unit s.1.spine,fun x hx => lub_le s (bounds x hx).2.2⟩

#print axioms lub_interval
#print axioms lub_int_coord
#print axioms lub_int_compare
#print axioms lub_int_normalize
#print axioms lub_int_restore
#print axioms lub_int_window
#print axioms lub_int_bounds
#print axioms lub_int_complete
#print axioms lub_interval_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
