import ReturnMeetTower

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

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Compare only simultaneous motions. Each unitary factor acts by such a
motion, and applying the Cayley argument to each slot gives skew commutation. -/
theorem uc_skews (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (test : ∀ D M, sc_pair Q D D → sc_pair Q M M → rs_natural Q D M)
    {x a y b : X} (i : Adjoint Q e f x a) (z : Plus Q e f x a o)
    (j : Adjoint Q e f y b) (w : Plus Q e f y b o) : CommutesAt Q e f x y := by
  have units {u v : X} (hu : UnitFactor Q e f u) (hv : UnitFactor Q e f v) :
      CommutesAt Q e f u v := by
    obtain ⟨D,d,ev⟩ := rs_common p anc ax hv
    obtain ⟨M,m,eu⟩ := rs_common p anc ax hu
    obtain ⟨r,vu⟩ := d.1.1 u
    obtain ⟨s,uv⟩ := m.1.1 v
    obtain rfl := sep _ _ (test D M d m ev eu vu uv)
    exact ⟨_,sc_product p m eu hv.radial uv,sc_product p d ev hu.radial vu⟩
  refine skew_commute p i.radial ?_ j w
  intro u v adj unit
  have hu : UnitFactor Q e f u := ⟨v,adj,unit⟩
  obtain ⟨_,ux,xu⟩ := skew_commute p adj.radial (fun {a b} h t => units hu ⟨b,h,t⟩) i z
  exact ⟨_,xu,ux⟩

/-- The trace is central by mixed commutation. Split and halve twice,
first against a skew factor and then against an arbitrary factor. -/
theorem uc_abelian (p : Spine Q e f o) (mixed : MixedCommute Q e f o)
    (skews : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y) :
    Abelian Q e f := by
  have ops := Seed.moves p.incidence p.moves
  have extend {t x : X} (rt : Radial Q e t)
      (h : ∀ {y b}, Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f t y)
      (rx : Radial Q e x) : CommutesAt Q e f t x := by
    obtain ⟨_,a⟩ := adjoint_exists p rx
    obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx a.1
    obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
    obtain ⟨_,_,bd,z,rest⟩ := skew_split p a tr double
    obtain ⟨_,v⟩ := p.product tr.1 rt
    have u := mixed_centre p mixed (a.add p (a.reverse p) tr (ops.commute p.origin tr)) v
    exact skew_halve p rt double (skew_sum p rest ⟨_,u,v⟩ (h bd z))
  intro t x y tx
  obtain ⟨rt,rx⟩ := product_axes tx
  have h {u v : X} (i : Adjoint Q e f u v) (z : Plus Q e f u v o) :
      CommutesAt Q e f t u := by
    obtain ⟨_,ut,tu⟩ := extend i.radial (fun a b => skews i z a b) rt
    exact ⟨_,tu,ut⟩
  obtain ⟨_,tx',xt⟩ := extend rt h rx
  exact p.incidence.rays.single tx' tx ▸ xt

#print axioms uc_skews
#print axioms uc_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
