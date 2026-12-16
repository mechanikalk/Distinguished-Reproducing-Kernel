import TransportResults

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- The midpoint and the coefficient of the even part are both constructed.
    No square root is selected as a function of its argument. -/
theorem pz_solve (w : rw_marked Q e o f M D P) (ac : Aligned Q e c) :
    ∃ d t s v y x n, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧
      IntrinsicSum Q t t s ∧ IntrinsicSum Q d v c ∧ am_mul Q e o s y v ∧
      am_mul Q e o x x y ∧ Aligned Q e x ∧ Aligned Q e n ∧ IntrinsicSum Q x n o := by
  obtain ⟨d,rd,ee,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨t,rt,de,_⟩ := ah_sum w rd am_unit
  obtain ⟨s,rs,tt,_⟩ := ah_sum w rt rt
  have pd := ro_rise w (ro_unit w).1 (ro_unit w) ee
  have pt := ro_rise w pd.1 (ro_unit w) de
  have ps := ro_rise w pt.1 pt tt
  obtain ⟨v,rv,vd,_⟩ := ah_subtract w ac rd
  obtain ⟨y,ys⟩ := ap_divide w rs rv ps.2
  obtain ⟨x,rx,xx⟩ := rr_root w (ad_axis w ys)
  obtain ⟨n,rn,nx,_⟩ := ah_subtract w (am_null w) rx
  exact ⟨d,t,s,v,y,x,n,ee,de,tt,an_swap w vd,ah_reverse w rs ys,xx,rx,rn,an_swap w nx⟩

/-- A multiplicative choice of cube roots on the full scalar line
    is impossible as soon as it must cover a nontrivial third root of unity.
    The relation need only preserve the unit and products. -/
theorem pz_cycle (xx : am_mul Q e o x x y)
    (xy : am_mul Q e o x y e) (ne : ¬ SameRow Q x e)
    (unit : ∀ r, H e r → SameRow Q r e)
    (mult : ∀ a b c u v z, H a u → H b v → am_mul Q e o a b c →
      am_mul Q e o u v z → H c z)
    (lift : ∃ r s, H x r ∧ am_mul Q e o r r s ∧ am_mul Q e o r s x) : False := by
  obtain ⟨r,s,xr,rr,rs⟩ := lift
  have ys := mult x x y r r s xr xr xx rr
  exact ne (unit x (mult x y e r s x xr ys xy rs))

#print axioms pz_solve
#print axioms pz_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
