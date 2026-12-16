import ReturnCentralOrientation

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

/-- Polarize normality at the sum of a self-adjoint and a skew-adjoint
scalar. The sum commutes with its trace, twice the first scalar. -/
theorem zcn_mixed (p : Spine Q e f o)
    (norm : ∀ {a b z}, Adjoint Q e f a b → Times Q e f a b z → Times Q e f b a z) :
    MixedCommute Q e f o := by
  intro a x y aa xy zero
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ax⟩ := ops.sum_exists p.origin aa.1 xy.radial
  obtain ⟨_,ay⟩ := ops.sum_exists p.origin aa.1 xy.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin aa.1 aa.1
  have uv := aa.add p xy ax ay
  have sum := p.plus_medial ax ay double zero (ops.plus_zero double.1 p.origin)
  obtain ⟨_,uu⟩ := p.product ax.1 ax.1
  obtain ⟨_,prod⟩ := p.product ax.1 ay.1
  obtain ⟨_,sq⟩ := p.product aa.1 aa.1
  obtain ⟨_,ua,au⟩ := skew_halve p ax.1 double
    (skew_sum p sum ⟨_,uu,uu⟩ ⟨_,prod,norm uv prod⟩)
  exact commute_remainder p ax ⟨_,sq,sq⟩ ⟨_,au,ua⟩

/-- A scalar and its adjoint give the two marked-ray diagonal
readings that test normality. -/
theorem zcn_ray (p : Spine Q e f o) (ab : Adjoint Q e f a b)
    (prod : Times Q e f a b t) : Projective.pairing Q e a a t := by
  have grid := p.row_zero ab.radial
  exact pair_grid p grid grid ab (adjoint_zero p) prod
    (p.times_zero_left (zero_axis p.origin))
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis prod) p.origin)

/-- The forward image of the mark under the first motion and the
backward image under its partner have equal diagonal readings
precisely when every scalar commutes with its adjoint. -/
theorem zcn_normal (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E) (dz : F o O)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (anc : Anchor R E) :
    (∀ A B, sc_pair Q A B → ∀ u v, A e u → B v e → ent_same Q u u v v) ↔
    ∀ {a b z}, Adjoint R E I a b → Times R E I a b z → Times R E I b a z := by
  constructor
  · intro test a b z ab prod
    have axis := rs_orbit_map d de dz sep (uc_initial g)
    rcases ct_partner axis ab.radial with rfl|⟨L,W,m,ea⟩
    · exact p.incidence.rays.single (p.times_zero_left ab.1) prod ▸ p.times_zero_right ab.1
    obtain ⟨b',be⟩ := m.2.1.2.1 E
    have eq := adjoint_unique p (rs_adjoint p anc m ea be) ab
    subst b'
    obtain ⟨u,du⟩ := d.right a
    obtain ⟨v,dv⟩ := d.right b
    have same := test _ _ (ir_pair d.flip m) u v ⟨_,_,de,du,ea⟩ ⟨_,_,dv,de,be⟩
    have read := (zcn_value g d de sep distinct p du du dv dv (zcn_ray p ab prod)).mp same
    obtain ⟨_,ba⟩ := p.product ab.1 ab.radial
    exact pair_unique p (zcn_ray p (ab.reverse p) ba) read ▸ ba
  intro norm A B m u v eu ve
  obtain ⟨a,du⟩ := d.left u
  obtain ⟨b,dv⟩ := d.left v
  have ab := rs_adjoint p anc (ir_pair d m) (a:=a) (b:=b) ⟨_,_,de,du,eu⟩ ⟨_,_,dv,de,ve⟩
  obtain ⟨_,prod⟩ := p.product ab.radial ab.1
  exact (zcn_value g d de sep distinct p du du dv dv (zcn_ray p ab prod)).mpr
    (zcn_ray p (ab.reverse p) (norm ab prod))
#print axioms zcn_mixed
#print axioms zcn_ray
#print axioms zcn_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

