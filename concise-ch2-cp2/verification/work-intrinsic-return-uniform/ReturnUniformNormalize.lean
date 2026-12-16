import ReturnUniformExchange
import ReturnUniformChange
import ReturnUniformRigidFreeze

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


/-- The intrinsic addition just derived supplies a parallel motion with
    no stationary row. This claim needs only that the increment is live. -/
theorem uf_translate (g : gr_base Q e o M) (na : ¬ Origin Q a) :
    Generation.Parallel Q (IntrinsicSum Q a) ∧ IntrinsicSum Q a o a ∧
    ∀ x y, IntrinsicSum Q a x y → ¬ SameRow Q x y := by
  have law := uf_addition g
  have r := law.reversible
  refine ⟨⟨r.total a,r.onto a,fun n l h =>
    ⟨fun t => r.compatible n ident t l h,r.back n l h⟩⟩,(r.zero law.origin a).2,?_⟩
  intro x y sum row
  obtain ⟨v,vx⟩ := r.total x a
  have same := law.cancel vx (r.zero law.origin x).2
    (fun t => (law.comm vx sum t).trans (row t).symm)
  exact na (fun t h => law.origin t ((same t).mp h))

/-- At fixed marks the entire growth law is equivalent to one contact
    between a point and its additive inverse. -/
theorem uf_calibrated (g : gr_base Q e o M) :
    gr_return Q e o M ↔ ∃ t, IntrinsicSum Q e t o ∧ Q e t := by
  constructor
  · intro h
    have j := gr_exact.mp h
    obtain ⟨_,_,_,_,_,a,ao,ae⟩ := ex_projections j
    exact ⟨a,(ex_add j _ _).mpr ⟨o,ao,fun _ => Iff.rfl⟩,g.1 _ _ ae⟩
  rintro ⟨t,sum,et⟩
  obtain ⟨p,oe,free⟩ := uf_translate g (ex_live_e g.1 g.2.1)
  apply (gr_nostop g).mpr
  intro x _ xx
  obtain ⟨v,xv⟩ := p.total x
  exact free x v xv (uf_rigid_predecessor g p oe sum (g.1 _ _ et) xx xv)

/-- Transport the original motion to any radial point incident with
    its opposite. The new displacement is built from the old one. -/
theorem uf_rebase (g : gr_base Q e o M) (ra : Radial Q e a)
    (sum : IntrinsicSum Q a b o) (hit : Q a b) :
    ∃ U V, sc_pair Q U V ∧ U e a ∧ gr_return Q a o (Chain (Reverse V) (Chain M U)) := by
  have na : a≠o := fun eq => (gr_origin g).1 _ (eq ▸ hit)
  obtain ⟨U,V,d,ea⟩ := (ct_partner (gr_local g) ra).resolve_left na
  exact ⟨U,V,d,ea,(uf_calibrated (uf_change_base g d ea)).mpr ⟨b,sum,hit⟩⟩

/-- A positive dichotomy on the original axis. No growth condition,
    numerical mark, decision for equality or no-loop condition is required. -/
theorem uf_dichotomy (g : gr_base Q e o M) :
    (∃ a, Radial Q e a ∧ Q a a) ∨
    (∃ a U V, Radial Q e a ∧ sc_pair Q U V ∧ U e a ∧
      gr_return Q a o (Chain (Reverse V) (Chain M U))) := by
  obtain ⟨a,b,U,V,ra,d,ab,ba,hit⟩ := uf_exchange g
  rcases uf_sign g d ab ba hit with loop|sum
  · exact .inl ⟨a,ra,loop⟩
  obtain ⟨P,R,m,ea,r⟩ := uf_rebase g ra sum hit
  exact .inr ⟨a,P,R,ra,m,ea,r⟩

theorem uf_clean (h : gr_return Q e o M) (x : X) : ¬ Q x x := by
  obtain ⟨b,c⟩ := ex_reconstruct (gr_exact.mp h)
  exact rb_clean b c x

/-- Irreflexivity exactly decides existence anywhere in the relation. -/
theorem uf_iff (g : gr_base Q e o M) :
    (∃ a b N, gr_return Q a b N) ↔ ∀ x, ¬ Q x x := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact uf_clean h
  intro clean
  obtain ⟨a,U,V,_,_,_,r⟩ := (uf_dichotomy g).resolve_left fun ⟨x,_,xx⟩ => clean x xx
  exact ⟨a,o,_,r⟩

theorem uf_impossible (g : gr_base Q e o M) :
    (¬ ∃ a b N, gr_return Q a b N) ↔ ∃ x, Radial Q e x ∧ Q x x := by
  constructor
  · intro bad
    exact (uf_dichotomy g).resolve_right fun ⟨a,_,_,_,_,_,r⟩ => bad ⟨a,o,_,r⟩
  exact fun ⟨x,_,xx⟩ h => (uf_iff g).mp h x xx

#print axioms uf_translate
#print axioms uf_calibrated
#print axioms uf_rebase
#print axioms uf_dichotomy
#print axioms uf_clean
#print axioms uf_iff
#print axioms uf_impossible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
