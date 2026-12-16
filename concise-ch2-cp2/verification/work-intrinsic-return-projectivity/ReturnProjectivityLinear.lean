import ReturnProjectivityBase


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

theorem pj_grid (p : Spine Q e f o) (g : Grid Q e f a b x) (row : SameRow Q x y) :
    Grid Q e f a b y := by
  obtain ⟨_,_,h⟩ := p.cover y
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g h row
  exact h

theorem pj_add (p : Spine Q e f o) (m : pj_pair Q M N)
    (mx : M x u) (my : M y v) (mz : M z w) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w := by
  obtain ⟨t,add⟩ := sum_full p u v
  have row : SameRow Q t w := by
    intro k
    obtain ⟨j,nj⟩ := m.2.1.2 k
    obtain ⟨_,ra,xa,_⟩ := pair_value p x j
    obtain ⟨_,rb,yb,_⟩ := pair_value p y j
    obtain ⟨_,ab⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra rb
    have tk := add_first p add (pj_read p m mx nj xa) (pj_read p m my nj yb) ab
    have wk := pj_read p m mz nj (add_first p s xa yb ab)
    exact (pair_hit p tk).trans (pair_hit p wk).symm
  obtain ⟨_,_,_,_,_,_,gu,gv,i,j,gt⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr add
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gu,gv,i,j,pj_grid p gt row⟩

theorem pj_scale (p : Spine Q e f o) (m : pj_pair Q M N)
    (mx : M x u) (my : M y v) (s : ProjectiveScale Q e a x y) :
    ProjectiveScale Q e a u v := by
  obtain ⟨t,sc⟩ := scale_full p s.1 u
  have row : SameRow Q t v := by
    intro k
    obtain ⟨j,nj⟩ := m.2.1.2 k
    obtain ⟨_,rb,xb,_⟩ := pair_value p x j
    obtain ⟨_,ab⟩ := p.product s.1 rb
    have tk := scale_pairing_left p sc (pj_read p m mx nj xb) ab
    have vk := pj_read p m my nj (scale_pairing_left p s xb ab)
    exact (pair_hit p tk).trans (pair_hit p vk).symm
  obtain ⟨r,D,z,d,de,du,zt⟩ := sc
  exact ⟨r,D,z,d,de,du,fun i => (zt i).trans (row i)⟩

theorem pj_compose (p : Spine Q e f o) (xy : ProjectiveScale Q e a x y)
    (yz : ProjectiveScale Q e b y z) (ba : Times Q e f b a c) :
    ProjectiveScale Q e c x z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,ai,aj,gy⟩ := scaled_axes p gx xy
  obtain ⟨_,_,bk,bl,gz⟩ := scaled_axes p gy yz
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨product_axis ba,_,_,_,_,gx,p.associate ba ai bk,p.associate ba aj bl,gz⟩

theorem pj_distribute (p : Spine Q e f o) (s : IntrinsicSum Q x y z)
    (a : ProjectiveScale Q e k x u) (b : ProjectiveScale Q e k y v)
    (c : ProjectiveScale Q e k z w) : IntrinsicSum Q u v w := by
  obtain ⟨_,_,_,_,_,_,gx,gy,i,j,gz⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr s
  obtain ⟨_,_,xa,xb,gu⟩ := scaled_axes p gx a
  obtain ⟨_,_,ya,yb,gv⟩ := scaled_axes p gy b
  obtain ⟨_,_,za,zb,gw⟩ := scaled_axes p gz c
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gu,gv,p.left_dist i xa ya za,p.left_dist j xb yb zb,gw⟩

#print axioms pj_grid
#print axioms pj_add
#print axioms pj_scale
#print axioms pj_compose
#print axioms pj_distribute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
