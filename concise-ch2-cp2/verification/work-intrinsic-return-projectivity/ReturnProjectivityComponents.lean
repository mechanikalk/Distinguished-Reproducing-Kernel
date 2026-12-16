import ReturnProjectivityLinear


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

theorem pj_zero (p : Spine Q e f o) (ho : Origin Q a) (s : ProjectiveScale Q e a x u) :
    u=o := by
  obtain rfl := p.pin ho
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,h,k,gu⟩ := scaled_axes p gx s
  obtain rfl := p.incidence.rays.single h (p.times_zero_left gx.1)
  obtain rfl := p.incidence.rays.single k (p.times_zero_left gx.2.1)
  exact p.pin (fun w t => p.origin w ((p.labels gu (p.row_zero (zero_axis p.origin)) w).mp t))

theorem pj_row (s : ProjectiveScale Q e a x u) (r : SameRow Q u v) :
    ProjectiveScale Q e a x v := by
  obtain ⟨ra,D,y,d,de,dx,yu⟩ := s
  exact ⟨ra,D,y,d,de,dx,fun i => (yu i).trans (r i)⟩

theorem pj_direction (s : ProjectiveScale Q e a x u) : Aligned Q x u := by
  obtain ⟨_,_,w,l,_,xw,wu⟩ := s
  exact ⟨w,l.ray xw,wu⟩

theorem pj_same (p : Spine Q e f o) (r : ProjectiveScale Q e c x u)
    (t : ProjectiveScale Q e c x v) : SameRow Q u v := by
  obtain ⟨_,_,gh⟩ := p.cover x
  obtain ⟨_,_,f₁,f₂,gr⟩ := scaled_axes p gh r
  obtain ⟨_,_,g₁,g₂,gt⟩ := scaled_axes p gh t
  obtain rfl := p.incidence.rays.single f₁ g₁
  obtain rfl := p.incidence.rays.single f₂ g₂
  exact p.labels gr gt

/-- A third direction has both coordinates live in the first two. -/
theorem pj_mixed (p : Spine Q e f o) (xz : ¬ Aligned Q x z) (yz : ¬ Aligned Q y z)
    (ax : ProjectiveScale Q e a x u) (byv : ProjectiveScale Q e b y v)
    (s : IntrinsicSum Q u v z) : ¬ Origin Q a ∧ ¬ Origin Q b := by
  have t := sum_laws p
  constructor
  · intro zero
    have eq := pj_zero p zero ax
    subst u
    exact yz (pj_direction (pj_row byv (t.single (t.reversible.zero p.origin v).1 s)))
  intro zero
  have eq := pj_zero p zero byv
  subst v
  exact xz (pj_direction (pj_row ax (t.single (t.reversible.zero p.origin u).2 s)))

/-- Commutativity lets a shared multiplier pass through a change
    of coordinates. -/
theorem pj_component (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (mx : M x i) (mu : M u j) (kx : ProjectiveScale Q e k x i)
    (ax : ProjectiveScale Q e a x u) : ProjectiveScale Q e k u j := by
  obtain ⟨_,ak⟩ := p.product ax.1 kx.1
  obtain ⟨_,ku⟩ := scale_full p kx.1 u
  have left := pj_compose p kx (pj_scale p m mx mu ax) ak
  exact pj_row ku (pj_same p (pj_compose p ax ku (ab ak)) left)

theorem pj_combine (p : Spine Q e f o) (ab : Abelian Q e f) (m : pj_pair Q M N)
    (mx : M x i) (my : M y j) (mz : M z w)
    (kx : ProjectiveScale Q e k x i) (ky : ProjectiveScale Q e k y j)
    (ax : ProjectiveScale Q e a x u) (byv : ProjectiveScale Q e b y v)
    (s : IntrinsicSum Q u v z) : ProjectiveScale Q e k z w := by
  obtain ⟨_,mu⟩ := m.1.1 u
  obtain ⟨_,mv⟩ := m.1.1 v
  obtain ⟨_,kz⟩ := scale_full p kx.1 z
  have l := pj_component p ab m mx mu kx ax
  have r := pj_component p ab m my mv ky byv
  exact pj_row kz ((sum_laws p).single (pj_distribute p s l r kz) (pj_add p m mu mv mz s))

#print axioms pj_zero
#print axioms pj_row
#print axioms pj_direction
#print axioms pj_same
#print axioms pj_mixed
#print axioms pj_component
#print axioms pj_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
