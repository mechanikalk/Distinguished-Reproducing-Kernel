import RepeatResponse

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

open Common (Restrict)

variable {P : Prop}

theorem bad_swap (r : ReturnsAt K e f o) (h : Reports K e o) :
    ∃ D : X → X → Prop, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧
      D o o ∧ D e e ∧ ¬ Transport K D ∧ ¬ Corresponds D K K := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have a := d.1.geometry.anchor
  obtain ⟨_,tr⟩ := has_script h
  obtain ⟨i,j,star,ij,_⟩ := tr.1
  have ad := (conjugate_iff p a).mp ((projective_star_iff p).mp star)
  have ie : i≠e := by
    intro k
    subst i
    have je := adjoint_unique p ad (adjoint_unit p)
    exact Polar.clean p a e (je ▸ ij)
  have je : j≠e := by
    intro k
    subst j
    exact ie (adjoint_unique p (ad.reverse p) (adjoint_unit p))
  have io : i≠o := fun q => p.origin j (q ▸ ij)
  have ei : ¬ Links K e i := fun q =>
    je (Marks.unique d star.1 star.2.1 (.inl rfl) (.inl ij) (.inl (links_swap q)))
  obtain ⟨b,rb,tag⟩ := Marks.total d (x:=e) (.inl rfl)
  have eb := tag.resolve_right (fun z => p.unit z.1)
  have bo : b≠o := fun q => p.origin e (q ▸ links_swap eb)
  have be : b≠e := fun q => Polar.clean p a e (q ▸ eb)
  have bi : b≠i := fun q => ei (q ▸ eb)
  obtain ⟨D,c,m,inv,swap,fix⟩ := SymReturn.axis_swap p rb star.1 bi
  have doo := fix o (Ne.symm bo) (Ne.symm io)
  have dee := fix e (Ne.symm be) (Ne.symm ie)
  have fail : ¬ Bridge (Links K) (Links K) D := fun t => ei ((t.edge dee swap).mp eb)
  exact ⟨D,c,m,inv,doo,dee,fun t => fail (Transport.links t),
    fun g => fail ((SymmetryTest.graph_iff r).mp g).1⟩

theorem extra (r : ReturnsAt K e f o) (h : Reports K e o)
    (a : Agree L (Restrict K o P)) (n : ¬ P) :
    ∃ D, Corresponds D L L ∧ ¬ Corresponds D K K := by
  obtain ⟨D,c,m,_,z,u,_,bad⟩ := bad_swap r h
  have small (x y b) (v : L x y b) : x=o ∧ y=o ∧ b=e := by
    obtain ⟨k,p⟩ := (a x y b).mp v
    obtain ⟨rfl,rfl⟩ := p.resolve_right n
    exact ⟨rfl,rfl,single r k (r.1.1 _)⟩
  exact ⟨D,(tiny_symmetry small c m z u).2,bad⟩

theorem symmetries (r : ReturnsAt K e f o) (h : Reports K e o)
    (a : Agree L (Restrict K o P)) :
    (∀ D, Corresponds D L L ↔ Corresponds D K K) ↔ ¬ ¬ P := by
  constructor
  · intro same n
    obtain ⟨D,t,b⟩ := extra r h a n
    exact b ((same D).mp t)
  intro nn D
  refine ⟨fun m => ⟨m.1,?_⟩,Common.forward r a⟩
  intro x y z u v w dx dy dz
  have send (p : P) : K x y z ↔ K u v w := by
    have eq := (Common.fixed_iff r a).mpr p
    exact (eq _ _ _).trans ((m.2 dx dy dz).trans (eq _ _ _).symm)
  exact ⟨fun v => Common.stable_value r (fun no => nn (fun p => no ((send p).mp v))),
    fun v => Common.stable_value r (fun no => nn (fun p => no ((send p).mpr v)))⟩

theorem shared_symmetries (r : ReturnsAt K e f o) (h : Reports K e o) :
    (∀ D, Corresponds D (Common.Shared K e) (Common.Shared K e) ↔ Corresponds D K K) ↔
    ¬ ¬ (∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z) :=
  symmetries r h (simultaneous r h)

#print axioms bad_swap
#print axioms extra
#print axioms symmetries
#print axioms shared_symmetries

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
