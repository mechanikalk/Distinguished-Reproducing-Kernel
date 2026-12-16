import ActionCriterion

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

namespace ActionFrame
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

/- Totality and determinacy inside Prop require no evaluator. -/
theorem value (r : ReturnsAt K e f o) (x y : X) : AxisValue (Links K) e (K x y) := by
  have eq := r.source.height_iff.mpr r
  obtain ⟨a,ra,ha,one⟩ := r.source.height_value x y
  exact ⟨a,ra,(eq x y a).mpr ha,fun b hb => one b ((eq x y b).mp hb)⟩

theorem single (r : ReturnsAt K e f o) (h : K x y a) (k : K x y b) : a=b := by
  obtain ⟨_,_,_,one⟩ := value r x y
  exact (one _ h).trans (one _ k).symm

theorem phase_occurs (r : ReturnsAt K e f o)
    (g : Generator (Links K) e i) :
    ∃ x, Radial (Links K) e x ∧ K x e i := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have comm : Abelian (Links K) e f := fun {_ _ _} h => dilation_order p anc d.2 h
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨j,h,m,z⟩ := generator_phase p anc comm g
  obtain ⟨x,hx⟩ := ops.solve p.origin (.inl rfl) h.1
  obtain ⟨_,jj⟩ := p.product h.1 h.1
  obtain ⟨_,cu⟩ := p.product (product_axis jj) h.1
  have neg := Cartesian.phase_square p (phase_reverse p h m z) jj
  have eq := ops.cancel p.origin (p.right_dist neg (p.unit_left h.1) cu
    (p.times_zero_left h.1)) (ops.commute p.origin z)
  have tab := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
  have mul := p.incidence.projective_times p.moves
  exact ⟨x,((p.incidence.projective_plus p.moves _ _ _).mpr hx).2.1,
    (tab x e i).mpr ⟨_,p.unit_form hx,_,(mul _ _ _).mpr jj,(mul _ _ _).mpr (eq ▸ cu)⟩⟩

theorem pair_phase (r : ReturnsAt K e f o) (ha : K x y a) (hb : K y x b) :
    K a b o ↔ Generator (Links K) e a := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have tab := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
  have t := compact_adjoint p ((tab x y a).mp ha) ((tab y x b).mp hb)
  constructor
  · intro h
    have edge := (compact_zero p anc ((tab a b o).mp h)).mp p.origin
    exact (generator_edge d).mpr ⟨_,(projective_star_iff p).mpr (adjoint_conjugate p anc t),edge⟩
  intro g
  obtain ⟨_,s,m⟩ := (generator_edge d).mp g
  have eq := adjoint_unique p ((conjugate_iff p anc).mp ((projective_star_iff p).mp s)) t
  obtain ⟨z,_,q,_⟩ := value r a b
  exact p.pin ((compact_zero p anc ((tab a b z).mp q)).mpr (eq ▸ m)) ▸ q

theorem label_phase (r : ReturnsAt K e f o) (a : X) :
    Generator (Links K) e a ↔ ∃ x, Radial (Links K) e x ∧ K x e a ∧ ∃ b, K e x b ∧ K a b o := by
  constructor
  · intro g
    obtain ⟨x,rx,u⟩ := phase_occurs r g
    obtain ⟨b,_,v,_⟩ := value r e x
    exact ⟨x,rx,u,b,v,(pair_phase r u v).mpr g⟩
  rintro ⟨x,_,u,_,v,h⟩
  exact (pair_phase r u v).mp h

theorem two_phases (r : ReturnsAt K e f o)
    (h : CentreRoots K) :
    let P := Links K
    ∃ i j, i≠j ∧ Plus P e f i j o ∧ Adjoint P e f i j ∧
      PlaneAt P e f o i e ∧ PlaneAt P e f o j e ∧
      (∀ a, (∃ x, Radial P e x ∧ K x e a ∧ ∃ b, K e x b ∧ K a b o) ↔ a=i ∨ a=j) ∧
      ∀ x y a b, K x y a → K y x b → (K a b o ↔ a=i ∨ a=j) := by
  intro P
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have m : Abelian P e f := fun {_ _ _} t => dilation_order p anc d.2 t
  obtain ⟨_,i,g⟩ := phase_tests_iff.mp ((centre_roots_iff r.source).mp h)
  have q := generator_phase p anc m g
  obtain ⟨j,ne,s,pair⟩ := phase_pair p anc m q
  have both (a) : Generator P e a ↔ a=i ∨ a=j :=
    Iff.trans ⟨fun v => (phase_image_iff p anc).mpr (generator_phase p anc m v),
      fun v => phase_generator p anc ((phase_image_iff p anc).mp v)⟩ (pair a)
  have plane (a) (v : Generator P e a) : PlaneAt P e f o a e := by
    obtain ⟨_,adj,unit,neg⟩ := generator_phase p anc m v
    exact make_plane p m adj neg (fun z => (generator_edge d).mp v |>.elim
      (fun b h => z b h.2)) unit
  obtain ⟨_,ij,_,neg⟩ := q
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin neg s
  exact ⟨i,j,ne,s,eq ▸ ij,plane i g,plane j ((both j).mpr (.inr rfl)),
    fun a => (label_phase r a).symm.trans (both a),
    fun _ _ _ _ h k => (pair_phase r h k).trans (both _)⟩


#print axioms value
#print axioms single
#print axioms phase_occurs
#print axioms pair_phase
#print axioms label_phase
#print axioms two_phases

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
