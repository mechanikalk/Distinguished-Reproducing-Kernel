import ReturnDiagonalRecord
import ReturnDiagonalModels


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

/-- For each old row there is only one possible phase mapping b
    to its second coordinate. Retain it exactly when it is unitary. -/
theorem ca_excluded (p : Spine Q e f o) (rb : Radial Q e b) (nb : ¬ Origin Q b)
    {S : X → Prop} (batch : Batch S) :
    ∃ U, FiniteSites U ∧ U e ∧ (∀ u, U u → UnitFactor Q e f u) ∧
      ∀ {z a c u}, S z → Grid Q e f a c z → Times Q e f u b c → UnitFactor Q e f u → U u := by
  let R := fun z u => UnitFactor Q e f u ∧ ∃ a c, Grid Q e f a c z ∧ Times Q e f u b c
  let V := fun u => u=e ∨ ∃ z, S z ∧ R z u
  have fin : Batch V := by
    apply Release.gather R batch (Release.single e)
    intro z B fb
    obtain ⟨a,c,gz⟩ := p.cover z
    obtain ⟨u,ru,ub,only⟩ := p.divide_right rb nb gz.2.1
    have exact' (x : X) : R z x ↔ x=u ∧ UnitFactor Q e f u := by
      constructor
      · rintro ⟨ux,_,_,g,xb⟩
        have eq := only x (p.height g gz (fun _ => Iff.rfl) ▸ xb)
        exact ⟨eq,eq ▸ ux⟩
      rintro ⟨rfl,uu⟩
      exact ⟨uu,a,c,gz,ub⟩
    obtain ⟨v,uv⟩ := adjoint_exists p ru
    obtain ⟨w,m⟩ := p.product ru uv.1
    rcases axis_split p (product_axis m) (show Radial Q e e from .inl rfl) with eq|ne
    · have uu : UnitFactor Q e f u := ⟨v,uv,eq ▸ m⟩
      exact Release.reindex (Release.insert u fb) (fun x =>
        or_congr Iff.rfl ((exact' x).trans ⟨And.left,fun h => ⟨h,uu⟩⟩))
    have bad : ¬ UnitFactor Q e f u := by
      rintro ⟨_,adj,k⟩
      obtain rfl := adjoint_unique p adj uv
      exact ne (p.incidence.rays.single m k)
    exact Release.reindex fb (fun x =>
      ⟨fun h => h.elim id (fun k => (bad ((exact' x).mp k).2).elim),Or.inl⟩)
  have unit : ∀ u, V u → UnitFactor Q e f u := by
    rintro u (rfl|⟨_,_,h,_⟩)
    · exact ⟨_,adjoint_unit p,p.unit_left (.inl rfl)⟩
    exact h
  obtain ⟨U,fu,read⟩ := pp_sites p fin (fun u h => (unit u h).radial)
  exact ⟨U,fu,(read e).mp (.inl rfl),fun u h => unit u ((read u).mpr h),
    fun sz gz ub uu => (read _).mp (.inr ⟨_,sz,uu,_,_,gz,ub⟩)⟩

/-- Vary the unitary factor of a nonzero second coordinate, keeping
    its norm and the first coordinate. This escapes every finite batch
    even when previous observations identify multiple names. -/
theorem ca_fresh (r : ReturnsAt K e f o) (full : cl_full K)
    (ra : Radial (Links K) e a) (sk : SquareValue (Links K) e f k)
    (nk : ¬ Origin (Links K) k) {S : X → Prop} (batch : Batch S) :
    ∃ y c d, Grid (Links K) e f a c y ∧ Adjoint (Links K) e f c d ∧
      Times (Links K) e f c d k ∧ (∀ z, S z → ¬ SameRow (Links K) y z) := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨b,m,bm,prod⟩ := sk
  have nb := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr prod) nk).1
  obtain ⟨U,fu,ue,unit,cover⟩ := ca_excluded p bm.radial nb batch
  have halves : ∀ u, UnitFactor (Links K) e f u →
      ∃ v, UnitFactor (Links K) e f v ∧ Times (Links K) e f v v u := by
    intro u h
    obtain ⟨v,vv⟩ := cl_squares r full u h.radial
    exact ⟨v,script_sign_unit_root p ab vv h,vv⟩
  obtain ⟨_,x,_,⟨ux,_⟩,fresh⟩ := ReversalAxis.fresh_scalar p anc ab halves fu ⟨e,ue⟩ unit
  obtain ⟨v,xv,one⟩ := id ux
  obtain ⟨c,xb⟩ := p.product xv.radial bm.radial
  obtain ⟨d,vm⟩ := p.product xv.1 bm.1
  obtain ⟨y,gy⟩ := p.incidence.make p.moves ra (product_axis xb)
  refine ⟨y,c,d,gy,xv.product p bm xb (ab vm),
    product_rectangle p ab xb vm one prod (p.unit_left (product_axis prod)),?_⟩
  intro z sz row
  obtain ⟨_,_,gz⟩ := p.cover z
  exact fresh (cover sz gz (p.height gy gz row ▸ xb) ux)

#print axioms ca_excluded
#print axioms ca_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
