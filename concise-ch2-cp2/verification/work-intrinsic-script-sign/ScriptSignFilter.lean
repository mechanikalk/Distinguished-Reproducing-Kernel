import ScriptSignSites
import ScriptSignLink

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

open Ordered ReversalAxis

/-- Divide the mixed pairing by the nonzero self-pairing. The target
    is a partner exactly when the coefficient is live and its projection
    has the target row. -/
theorem script_sign_partner_projection (r : ReturnsAt K e f o)
    (nx : ¬ Origin (Links K) x) (y : X) :
    ∃ a z, ProjectiveScale (Links K) e a x z ∧
      (Partner K x y ↔ ¬ Origin (Links K) a ∧ SameRow (Links K) z y) := by
  have p := r.spine
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨a,ra,_,only⟩ := p.divide_right xx.1 ((diagonal_live p xx).mp nx) yx.1
  obtain ⟨z,az⟩ := scale_full p ra x
  refine ⟨a,z,az,?_⟩
  constructor
  · rintro ⟨M,N,link,xy⟩
    obtain ⟨b,eb⟩ := link.1.1 e
    obtain ⟨rb,nb,read⟩ := script_sign_linked_read r link eb
    have byx := read x y xy
    obtain ⟨_,bn⟩ := p.product rb xx.1
    obtain rfl := only b (pair_unique p (scale_pairing_left p byx xx bn) yx ▸ bn)
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,_,au,av,gz⟩ := scaled_axes p gx az
    obtain ⟨_,_,bu,bv,gy⟩ := scaled_axes p gx byx
    obtain rfl := p.incidence.rays.single au bu
    obtain rfl := p.incidence.rays.single av bv
    exact ⟨nb,p.labels gz gy⟩
  rintro ⟨na,row⟩
  obtain ⟨N,link⟩ := script_sign_linked_scale r ra na
  obtain ⟨_,D,w,d,de,dx,s⟩ := az
  exact ⟨_,N,link,ra,D,w,d,de,dx,fun t => (s t).trans (row t)⟩

theorem script_sign_row_dec (p : Spine Q e f o) (x y : X) :
    SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,h⟩ := p.cover y
  rcases scalar_dec p g.1 h.1 with rfl|ne
  · rcases scalar_dec p g.2.1 h.2.1 with rfl|ne
    · exact .inl (p.labels g h)
    exact .inr fun s => ne (p.incidence.coords p.moves g h s).2
  exact .inr fun s => ne (p.incidence.coords p.moves g h s).1

theorem script_sign_partner_dec (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (y : X) : Partner K x y ∨ ¬ Partner K x y := by
  obtain ⟨_,z,az,test⟩ := script_sign_partner_projection r nx y
  rcases r.spine.split az.1 with zero|live
  · exact .inr fun h => (test.mp h).1 zero
  rcases script_sign_row_dec r.spine z y with same|different
  · exact .inl (test.mpr ⟨live,same⟩)
  exact .inr fun h => different (test.mp h).2

/-- Restriction to one live orbit preserves finite batches without deciding
    equality of arbitrary representatives. -/
theorem script_sign_filter (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    {S : X → Prop} (batch : Batch S) : Batch (fun y => S y ∧ Partner K x y) := by
  obtain ⟨U,fin,eq⟩ := batch
  have sub : Batch (fun y => U y ∧ Partner K x y) := by
    refine fin (fun A => Batch (fun y => A y ∧ Partner K x y)) ?_ ?_
    · exact ⟨fun _ => False,fun _ init _ => init,fun _ => ⟨And.left,fun h => h.elim⟩⟩
    intro A a ih
    rcases script_sign_partner_dec r nx a with pa|no
    · apply Release.reindex (Release.insert a ih)
      intro y
      constructor
      · rintro ⟨old|rfl,h⟩
        · exact .inl ⟨old,h⟩
        exact .inr rfl
      rintro (⟨old,h⟩|rfl)
      · exact ⟨.inl old,h⟩
      exact ⟨.inr rfl,pa⟩
    apply Release.reindex ih
    intro y
    constructor
    · rintro ⟨old|rfl,h⟩
      · exact ⟨old,h⟩
      exact (no h).elim
    intro h
    exact ⟨.inl h.1,h.2⟩
  exact Release.reindex sub (fun y => and_congr (eq y) Iff.rfl)

#print axioms script_sign_partner_projection
#print axioms script_sign_row_dec
#print axioms script_sign_partner_dec
#print axioms script_sign_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
