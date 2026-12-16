import ReturnHomogeneousInvariance

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open HistoricalGram

namespace Exterior
variable {s : Bool} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


/-- The oriented two-by-two determinant. The defining equation is
the sum of the off-diagonal product and the value equals the diagonal product. -/
def minor (Q : X → X → Prop) (e f : X) (L M : X × X) (u : X) :=
  ∃ x y, Times Q e f L.1 M.2 x ∧ Times Q e f L.2 M.1 y ∧ Plus Q e f y u x

def row (Q : X → X → Prop) (e : X) (L : X × X) := Radial Q e L.1 ∧ Radial Q e L.2

def scale (Q : X → X → Prop) (e f a : X) (L M : X × X) :=
  Times Q e f a L.1 M.1 ∧ Times Q e f a L.2 M.2

def combine (Q : X → X → Prop) (e f : X) (s : Bool) (L M N : X × X) :=
  hg_sign Q e f s L.1 M.1 N.1 ∧ hg_sign Q e f s L.2 M.2 N.2

theorem minor_value (p : Spine Q e f o) (l : row Q e L) (m' : row Q e M) :
    ∃ u, Radial Q e u ∧ minor Q e f L M u := by
  obtain ⟨_,x⟩ := p.product l.1 m'.2
  obtain ⟨_,y⟩ := p.product l.2 m'.1
  obtain ⟨_,r,h⟩ := hg_sign_value p false (product_axis x) (product_axis y)
  exact ⟨_,r,_,_,x,y,h⟩

theorem minor_axis (p : Spine Q e f o) (h : minor Q e f L M u) : Radial Q e u := by
  obtain ⟨_,_,_,_,t⟩ := h
  exact ((p.incidence.projective_plus p.moves _ _ _).mpr t).2.1

theorem minor_single (p : Spine Q e f o)
    (l : minor Q e f L M u) (r : minor Q e f L M v) : u=v := by
  obtain ⟨_,_,a,b,c⟩ := l
  obtain ⟨_,_,d,h,i⟩ := r
  obtain rfl := p.incidence.rays.single a d
  obtain rfl := p.incidence.rays.single b h
  exact (Seed.moves p.incidence p.moves).cancel p.origin c i

theorem minor_zero (p : Spine Q e f o) (comm : Abelian Q e f) (l : row Q e L) :
    minor Q e f L L o := by
  obtain ⟨_,x⟩ := p.product l.1 l.2
  exact ⟨_,_,x,comm x,(Seed.moves p.incidence p.moves).plus_zero (product_axis x) p.origin⟩

theorem minor_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (a : Adjoint Q e f L.1 R.1) (b : Adjoint Q e f L.2 R.2)
    (c : Adjoint Q e f M.1 S.1) (d : Adjoint Q e f M.2 S.2)
    (x : minor Q e f L M u) (y : minor Q e f R S v) : Adjoint Q e f u v := by
  obtain ⟨_,_,i,j,h⟩ := x
  obtain ⟨_,_,k,l,r⟩ := y
  exact hg_sign_adj p (s:=false) (a.product p d i (comm k)) (b.product p c j (comm l)) h r

theorem minor_scale (p : Spine Q e f o) (comm : Abelian Q e f)
    (l : scale Q e f a L R) (m' : scale Q e f b M S)
    (h : minor Q e f L M u) (ab : Times Q e f a b c) (cu : Times Q e f c u v) :
    minor Q e f R S v := by
  obtain ⟨_,_,i,j,w⟩ := h
  obtain ⟨_,x⟩ := p.product (product_axis ab) (product_axis i)
  obtain ⟨_,y⟩ := p.product (product_axis ab) (product_axis j)
  exact ⟨_,_,product_rectangle p comm l.1 m'.2 ab i x,
    product_rectangle p comm l.2 m'.1 ab j y,p.left_dist w y cu x⟩

theorem scaled (h : scale Q e f a L R) : row Q e R :=
  ⟨product_axis h.1,product_axis h.2⟩

theorem combined (p : Spine Q e f o) (h : combine Q e f s L M N) : row Q e N := by
  cases s
  · exact ⟨((p.incidence.projective_plus p.moves _ _ _).mpr h.1).2.1,
      ((p.incidence.projective_plus p.moves _ _ _).mpr h.2).2.1⟩
  exact ⟨(show Plus Q e f L.1 M.1 N.1 from h.1).1,(show Plus Q e f L.2 M.2 N.2 from h.2).1⟩


theorem sign_axis (p : Spine Q e f o) (h : hg_sign Q e f s a b c) : Radial Q e c := by
  cases s
  · exact ((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1
  exact (show Plus Q e f a b c from h).1

theorem sign_sum (p : Spine Q e f o)
    (ij : hg_sign Q e f s i j k) (ab : hg_sign Q e f s a b c)
    (ia : Plus Q e f i a x) (jb : Plus Q e f j b y)
    (xy : hg_sign Q e f s x y z) : Plus Q e f k c z := by
  obtain ⟨_,h⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (sign_axis p ij) (sign_axis p ab)
  exact hg_sign_unique p (hg_sign_add p ij ab ia jb h) xy ▸ h

theorem minor_left (p : Spine Q e f o) (comm : Abelian Q e f)
    (h : combine Q e f s L M N)
    (l : minor Q e f L R a) (r : minor Q e f M R b) (sum : hg_sign Q e f s a b c) :
    minor Q e f N R c := by
  obtain ⟨_,_,i,j,w⟩ := l
  obtain ⟨_,_,k,m',t⟩ := r
  have n := combined p h
  obtain ⟨_,x⟩ := p.product n.1 (product_axes i).2
  obtain ⟨_,y⟩ := p.product n.2 (product_axes j).2
  have first := hg_sign_mul p h.1 (comm i) (comm k) (comm x)
  have second := hg_sign_mul p h.2 (comm j) (comm m') (comm y)
  exact ⟨_,_,x,y,sign_sum p second sum w t first⟩

theorem minor_right (p : Spine Q e f o) (h : combine Q e f s L M N)
    (l : minor Q e f R L a) (r : minor Q e f R M b) (sum : hg_sign Q e f s a b c) :
    minor Q e f R N c := by
  obtain ⟨_,_,i,j,w⟩ := l
  obtain ⟨_,_,k,m',t⟩ := r
  have n := combined p h
  obtain ⟨_,x⟩ := p.product (product_axes i).1 n.2
  obtain ⟨_,y⟩ := p.product (product_axes j).1 n.1
  have first := hg_sign_mul p h.1 j m' y
  have second := hg_sign_mul p h.2 i k x
  exact ⟨_,_,x,y,sign_sum p first sum w t second⟩

#print axioms minor
#print axioms row
#print axioms scale
#print axioms combine
#print axioms minor_value
#print axioms minor_axis
#print axioms minor_single
#print axioms minor_zero
#print axioms minor_adj
#print axioms minor_scale
#print axioms scaled
#print axioms combined
#print axioms sign_axis
#print axioms sign_sum
#print axioms minor_left
#print axioms minor_right

end Exterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
