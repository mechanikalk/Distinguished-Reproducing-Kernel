import FrameNativeScale

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- A skew comparison on an active row rules out the equal-point
    branch before any incidence test. -/
theorem signed_different (law : ReturnsAt K e f o)
    (nx : ¬ Origin (Links K) x) (pos : K u x a)
    (neg : Dual (Links K) e false u x b) (hit : Dual (Links K) e false a b o) :
    x ≠ u := by
  intro h
  subst u
  have p := law.spine
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  have z := (signed_nested_pole law pos neg xx xx).mp hit
  exact (diagonal_live p xx).mp nx (p.double_zero ⟨_,p.origin,z⟩)

/-- A point and proposed image can be tested entirely on the two
    tables. There are no unknown scalar operations on the left. -/
theorem signed_cell_iff (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    (let L := Dual (Links K) e false
     (¬ ∃ z, K x z o ∧ K u z o) ∧
       ∃ a b d, K u x a ∧ L u x b ∧ L a b o ∧ K x x d ∧ K u u d) ↔
    ∃ i, PhaseImage (Links K) e i ∧ ProjectiveScale (Links K) e i x u := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  constructor
  · rintro ⟨gap,a,b,d,pos,neg,hit,old,kept⟩
    obtain ⟨i,sc⟩ := radial_scale p nx (.inr (fun ⟨z,xz,uz⟩ =>
      gap ⟨z,(compact_link law).mpr xz,(compact_link law).mpr uz⟩))
    exact ⟨i,(signed_scale_selection law nx sc pos neg old).mp ⟨hit,kept⟩,sc⟩
  rintro ⟨i,ph,sc⟩
  obtain ⟨a,_,ax,_⟩ := Polar.dual_value p anc ab true u x
  have pos := (ag _ _ _).mpr ax
  obtain ⟨b,_,neg,_⟩ := Polar.dual_value p anc ab false u x
  obtain ⟨d,_,old,_⟩ := Release.rises law x
  obtain ⟨hit,kept⟩ := (signed_scale_selection law nx sc pos neg old).mpr ph
  refine ⟨?_,a,b,d,pos,neg,hit,old,kept⟩
  rintro ⟨z,xz,uz⟩
  obtain ⟨_,_,_,m,_,mv,row⟩ := sc
  rcases m.ray mv with eq|no
  · exact law.thin (eq.symm ▸ row) (signed_different law nx pos neg hit)
  exact no ⟨z,(compact_link law).mp xz,(row z).mpr ((compact_link law).mp uz)⟩

/-- Existence at any prescribed live row is equivalent to the same
    intrinsic central-root law of the compact table alone. -/
theorem signed_row_roots (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    (let L := Dual (Links K) e false
     ∃ u, (¬ ∃ z, K x z o ∧ K u z o) ∧
       ∃ a b d, K u x a ∧ L u x b ∧ L a b o ∧ K x x d ∧ K u u d) ↔
    CentreRoots K := by
  refine Iff.trans ?_ (Cycle.roots law)
  constructor
  · rintro ⟨u,obs⟩
    obtain ⟨i,ph,_⟩ := (signed_cell_iff law nx).mp obs
    exact ⟨i,(Cycle.phase_iff law).mpr ph⟩
  rintro ⟨i,j,h⟩
  have ph := (Cycle.phase_iff law).mp ⟨j,h⟩
  obtain ⟨u,sc⟩ := ((Cycle.phase_operator_iff law).mp ph).1 x
  exact ⟨u,(signed_cell_iff law nx).mpr ⟨i,ph,sc⟩⟩

/-- A single accepted pair extends to one relation acting on the
    whole state. It preserves both tables and is skew relative to
    the recovered pairing. Its square and fourth power are determined. -/
theorem signed_whole_transport (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (gap : ¬ ∃ z, K x z o ∧ K u z o) (pos : K u x a)
    (neg : Dual (Links K) e false u x b) (hit : Dual (Links K) e false a b o)
    (old : K x x d) (kept : K u u d) :
    let Q := Links K
    let L := Dual Q e false
    ∃ T : X → X → Prop, T x u ∧ (∀ y, ∃ v, T y v) ∧ (∀ v, ∃ y, T y v) ∧
      (∀ y v z w t, T y v → T z w → (K y z t ↔ K v w t) ∧ (L y z t ↔ L v w t)) ∧
      (∀ y v z w g h, T y v → T z w → Projective.pairing Q e v z g →
        Projective.pairing Q e y w h → Plus Q e f g h o) ∧
      (∀ y z, (∃ v, T y v ∧ T v z) ↔ IntrinsicSum Q y z o) ∧
      (∀ y z, (∃ v w t, T y v ∧ T v w ∧ T w t ∧ T t z) ↔ SameRow Q y z) := by
  intro Q L
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨i,ph,sc⟩ := (signed_cell_iff law nx).mp ⟨gap,a,b,d,pos,neg,hit,old,kept⟩
  obtain ⟨_,ij,prod,zero⟩ := (phase_image_iff p anc).mp ph
  obtain ⟨total,onto,move⟩ := Cycle.reproduces law ij prod zero
  refine ⟨ProjectiveScale Q e i,sc,total,onto,?_,((Cycle.phase_operator_iff law).mp ph).2.2,
    fun _ _ => Cycle.twice_iff law ij prod zero,fun _ _ => Cycle.four_iff law ij prod zero⟩
  intro y v z w t s r
  refine ⟨move _ _ _ _ _ s r,?_⟩
  exact exists_congr fun _ => and_congr
    (exists_congr fun k => and_congr (Cycle.rotate_pair p ab ij prod s r k) Iff.rfl) Iff.rfl

#print axioms signed_different
#print axioms signed_cell_iff
#print axioms signed_row_roots
#print axioms signed_whole_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
