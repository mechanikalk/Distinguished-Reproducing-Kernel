import ReturnCorFracBase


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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

/-- The product of the paired denominators clears both summands. -/
theorem cor_frac_add (s : Start Q e f o) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (i : cor_fraction Q e f R E F T x x')
    (j : cor_fraction Q e f R E F T y y') (xy : Plus Q e f x y z)
    (xy' : Plus R E F x' y' z') : cor_fraction Q e f R E F T z z' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨d,d',_,_,u,v,sd,nd,nd',dx,dx'⟩ := i
  obtain ⟨c,c',_,_,w,h,sc,nc,nc',cy,cy'⟩ := j
  obtain ⟨_,_,kk,dc,dc'⟩ := cor_mul p q m u w
  obtain ⟨_,_,ll,cn,cn'⟩ := cor_mul p q m w v
  obtain ⟨_,_,mm,da,da'⟩ := cor_mul p q m u h
  obtain ⟨_,kz⟩ := p.product (product_axis dc) xy.1
  obtain ⟨_,kz'⟩ := q.product (product_axis dc') xy'.1
  have sum := p.left_dist xy (p.associate (cx_ab s dc) dx cn) (p.associate dc cy da) kz
  have sum' := q.left_dist xy' (q.associate (cx_ab t dc') dx' cn') (q.associate dc' cy' da') kz'
  exact ⟨_,_,_,_,kk,m.2.2.2.1 ll mm sum sum',
    square_product p (unit_central (cx_ab s)) sd sc dc,
    p.product_nonzero nd nc dc,q.product_nonzero nd' nc' dc',kz,kz'⟩

theorem cor_frac_mul (s : Start Q e f o) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (i : cor_fraction Q e f R E F T x x')
    (j : cor_fraction Q e f R E F T y y') (xy : Times Q e f x y z)
    (xy' : Times R E F x' y' z') : cor_fraction Q e f R E F T z z' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨d,d',_,_,u,v,sd,nd,nd',dx,dx'⟩ := i
  obtain ⟨c,c',_,_,w,h,sc,nc,nc',cy,cy'⟩ := j
  obtain ⟨_,_,kk,dc,dc'⟩ := cor_mul p q m u w
  obtain ⟨_,_,ll,na,na'⟩ := cor_mul p q m v h
  exact ⟨_,_,_,_,kk,ll,square_product p (unit_central (cx_ab s)) sd sc dc,
    p.product_nonzero nd nc dc,q.product_nonzero nd' nc' dc',
    product_rectangle p (cx_ab s) dc xy dx cy na,
    product_rectangle q (cx_ab t) dc' xy' dx' cy' na'⟩

theorem cor_frac_part (s : Start Q e f o) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) :
    cor_part Q e f o R E F O (cor_fraction Q e f R E F T) :=
  ⟨cor_frac_embed s.1.spine t.1.spine m m.1,cor_frac_embed s.1.spine t.1.spine m m.2.1,
    fun i => cor_frac_fixed s t m i,fun i j => cor_frac_add s t m i j,
    fun i => cor_frac_neg s.1.spine t.1.spine m i,fun i j => cor_frac_mul s t m i j,
    fun i => cor_frac_sign s t m i⟩

#print axioms cor_frac_add
#print axioms cor_frac_mul
#print axioms cor_frac_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

