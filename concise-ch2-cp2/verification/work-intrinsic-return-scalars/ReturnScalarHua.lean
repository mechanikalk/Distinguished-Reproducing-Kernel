import ReturnScalarHuaLine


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

/-- The inverse of the sum of the two reciprocals recovers x(1−x).
    The two excluded inputs of the reciprocal computation are handled directly. -/
theorem cx_hua_square (s : Start Q e f o) (t : Start R E F O)
    (m : cx_inverse Q e f R E F T) (xi : T x I) (zj : T z J)
    (sq : Times Q e f x x z) : Times R E F I I J := by
  have p := s.1.spine
  have q := t.1.spine
  have ab : Abelian Q e f := (commute_abelian p).mp s.2.1
  have cd : Abelian R E F := (commute_abelian q).mp t.2.1
  have ax := (m.1 xi).1
  have ee := m.2.2.2.1
  rcases p.split ax.1 with hx|nx
  · obtain rfl := p.pin hx
    obtain rfl := p.incidence.rays.single sq (p.times_zero_left ax.1)
    have oo := cx_inverse_zero p q m
    have he := cx_inverse_single p q m xi oo
    have hz := cx_inverse_single p q m zj oo
    exact he.symm ▸ hz.symm ▸ q.times_zero_left (zero_axis q.origin)
  obtain ⟨r,ar,xr⟩ := cx_hua_complement p ax
  rcases p.split ar.1 with hr|nr
  · obtain rfl := p.pin hr
    have h := p.incidence.single p.moves
      ((Seed.moves p.incidence p.moves).plus_zero ax.1 p.origin) xr
    obtain rfl := h
    obtain rfl := p.incidence.rays.single sq (p.unit_left ax.1)
    have he := cx_inverse_single p q m xi ee
    have hz := cx_inverse_single p q m zj ee
    exact he.symm ▸ hz.symm ▸ q.unit_left (.inl rfl)
  obtain ⟨u,au,ru⟩ := cx_hua_reciprocal p ar nr
  obtain ⟨v,av,xv⟩ := cx_hua_reciprocal p ax nx
  obtain ⟨k,uv⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin au.1 av.1
  obtain ⟨w,xw⟩ := p.product ax.1 ar.1
  have wk := cx_hua_identity p ab xr ru xv uv xw
  have zw := p.left_dist xr sq xw (p.unit_right ax.1)
  obtain ⟨_,rr⟩ := m.2.1 r ar
  obtain ⟨_,uu⟩ := m.2.1 u au
  obtain ⟨_,vv⟩ := m.2.1 v av
  obtain ⟨_,kk⟩ := m.2.1 k (au.add p av uv uv)
  obtain ⟨_,ww⟩ := m.2.1 w (ax.product p ar xw (ab xw))
  exact cx_hua_resolve q cd ((m.2.2.2.2.1 xi rr ee).mp xr)
    ((m.2.2.2.2.2 rr uu).mp ru) ((m.2.2.2.2.2 xi vv).mp xv)
    ((m.2.2.2.2.1 uu vv kk).mp uv) ((m.2.2.2.2.2 ww kk).mp wk)
    ((m.2.2.2.2.1 zj ww xi).mp zw)

/-- Two is nonzero by anisotropy at the unit, so doubling can be cancelled. -/
theorem cx_hua_double (p : Spine Q e f o) (xx : Plus Q e f x x z)
    (yy : Plus Q e f y y z) : x=y := by
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,dd⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have nd : ¬ Origin Q d := by
    intro h
    have ue := p.unit_left re
    exact p.unit (first_zero p (adjoint_unit p) (adjoint_unit p) ue ue (p.pin h ▸ dd))
  have twice {a : X} (sum : Plus Q e f a a z) : Times Q e f a d z := by
    have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).1
    obtain ⟨_,mul⟩ := p.product ra dd.1
    have u := p.unit_right ra
    exact (p.incidence.single p.moves (p.left_dist dd u u mul) sum) ▸ mul
  exact p.cancel_right nd (twice xx) (twice yy)

/-- Polarization using only the operations on the reference line. -/
theorem cx_hua_polar (p : Spine Q e f o) (ab : Abelian Q e f)
    (xx : Times Q e f x x a) (yy : Times Q e f y y b)
    (xy : Plus Q e f x y k) (kk : Times Q e f k k c)
    (prod : Times Q e f x y z) (add : Plus Q e f a b d) (zz : Plus Q e f z z l) :
    Plus Q e f d l c := by
  obtain ⟨rx,ry,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr xy
  obtain ⟨_,xk⟩ := p.product rx xy.1
  obtain ⟨_,yk⟩ := p.product ry xy.1
  have xz := p.left_dist xy xx prod xk
  have yz := p.left_dist xy (ab prod) yy yk
  exact p.plus_medial add zz xz ((Seed.moves p.incidence p.moves).commute p.origin yz)
    (p.right_dist xy xk yk kk)

theorem cx_hua_polar_back (p : Spine Q e f o) (ab : Abelian Q e f)
    (xx : Times Q e f x x a) (yy : Times Q e f y y b)
    (xy : Plus Q e f x y k) (kk : Times Q e f k k c)
    (add : Plus Q e f a b d) (zz : Plus Q e f z z l) (dl : Plus Q e f d l c) :
    Times Q e f x y z := by
  obtain ⟨rx,ry,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr xy
  obtain ⟨w,prod⟩ := p.product rx ry
  have g := Seed.moves p.incidence p.moves
  obtain ⟨v,ww⟩ := g.sum_exists p.origin (product_axis prod) (product_axis prod)
  have dv := cx_hua_polar p ab xx yy xy kk prod add ww
  have vl := g.cancel p.origin dv dl
  exact cx_hua_double p (vl ▸ ww : Plus Q e f w w l) zz ▸ prod

theorem cx_hua_times (s : Start Q e f o) (t : Start R E F O)
    (m : cx_inverse Q e f R E F T) {H : Y} (xi : T x I) (yj : T y J)
    (zh : T z H) (prod : Times Q e f x y z) : Times R E F I J H := by
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have ab : Abelian Q e f := (commute_abelian p).mp s.2.1
  have cd : Abelian R E F := (commute_abelian q).mp t.2.1
  have ax := (m.1 xi).1
  have ay := (m.1 yj).1
  have az := (m.1 zh).1
  obtain ⟨a,xx⟩ := p.product ax.1 ax.1
  obtain ⟨b,yy⟩ := p.product ay.1 ay.1
  obtain ⟨k,xy⟩ := g.sum_exists p.origin ax.1 ay.1
  obtain ⟨c,kk⟩ := p.product xy.1 xy.1
  obtain ⟨d,add⟩ := g.sum_exists p.origin (product_axis xx) (product_axis yy)
  obtain ⟨l,zz⟩ := g.sum_exists p.origin az.1 az.1
  have dl := cx_hua_polar p ab xx yy xy kk prod add zz
  have aa := ax.product p ax xx xx
  have bb := ay.product p ay yy yy
  have ak := ax.add p ay xy xy
  obtain ⟨_,ta⟩ := m.2.1 a aa
  obtain ⟨_,tb⟩ := m.2.1 b bb
  obtain ⟨_,tk⟩ := m.2.1 k ak
  obtain ⟨_,tc⟩ := m.2.1 c (ak.product p ak kk kk)
  obtain ⟨_,td⟩ := m.2.1 d (aa.add p bb add add)
  obtain ⟨_,tl⟩ := m.2.1 l (az.add p az zz zz)
  exact cx_hua_polar_back q cd (cx_hua_square s t m xi ta xx) (cx_hua_square s t m yj tb yy)
    ((m.2.2.2.2.1 xi yj tk).mp xy) (cx_hua_square s t m tk tc kk)
    ((m.2.2.2.2.1 ta tb td).mp add) ((m.2.2.2.2.1 zh zh tl).mp zz)
    ((m.2.2.2.2.1 td tl tc).mp dl)

theorem cx_hua (s : Start Q e f o) (t : Start R E F O)
    (m : cx_inverse Q e f R E F T) : cx_fixed Q e f R E F T :=
  ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.2.1,fun a b c =>
    ⟨cx_hua_times s t m a b c,cx_hua_times t s (cx_inverse_flip m) a b c⟩⟩

theorem cx_hua_iff (s : Start Q e f o) (t : Start R E F O) :
    cx_inverse Q e f R E F T ↔ cx_fixed Q e f R E F T :=
  ⟨cx_hua s t,cx_inverse_of s t⟩

#print axioms cx_hua_square
#print axioms cx_hua_double
#print axioms cx_hua_polar
#print axioms cx_hua_polar_back
#print axioms cx_hua_times
#print axioms cx_hua
#print axioms cx_hua_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
