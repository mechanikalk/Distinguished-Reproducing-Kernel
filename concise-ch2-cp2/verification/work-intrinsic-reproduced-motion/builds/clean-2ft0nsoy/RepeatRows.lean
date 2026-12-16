import CommonEntry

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
open Common
open EdgeTest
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

/- Only predicates realized as rows are passed to the reader. -/
def ReadRows (Q : X → X → Prop) :=
  ∃ read : {s : X → Prop // ∃ x, ∀ w, s w ↔ Q x w} → X,
    ∀ s x, (∀ w, s.val w ↔ Q x w) → read s=x

/- A uniform choice restricted to predicates with exactly one witness. -/
def Describe (X : Type) :=
  ∃ choose : {P : X → Prop // ∃ x, P x ∧ ∀ y, P y → y=x} → X,
    ∀ s : {P : X → Prop // ∃ x, P x ∧ ∀ y, P y → y=x}, s.val (choose s)

/- Reading a realized row recovers the same point even when the row is
   presented through a uniquely satisfied predicate. Conversely, stable
   equality makes the representative of a realized row unique. -/
theorem read_iff (r : ReturnsAt K e f o) :
    ReadRows (Links K) ↔ StableEquality X ∧ Describe X := by
  constructor
  · rintro ⟨read,h⟩
    constructor
    · intro x y nn
      let s : {S : X → Prop // ∃ v, ∀ w, S w ↔ Links K v w} :=
        ⟨Links K x,x,fun _ => Iff.rfl⟩
      exact (h s x (fun _ => Iff.rfl)).symm.trans (h s y (nn_row r.spine nn))
    let row (P : X → Prop) (w : X) := ∃ x, P x ∧ Links K x w
    have realize (P : X → Prop) (x : X) (px : P x) (un : ∀ y, P y → y=x) :
        ∀ w, row P w ↔ Links K x w := by
      intro w
      exact ⟨fun ⟨y,py,q⟩ => un y py ▸ q, fun q => ⟨x,px,q⟩⟩
    refine ⟨fun s => read ⟨row s.val,s.property.imp (fun x h => realize _ x h.1 h.2)⟩,?_⟩
    intro s
    obtain ⟨x,px,un⟩ := s.property
    have eq := h ⟨row s.val,x,realize _ x px un⟩ x (realize _ x px un)
    exact Eq.mp (congrArg s.val eq.symm) px
  rintro ⟨stable,choose,h⟩
  let fits (s : X → Prop) (x : X) := ∀ w, s w ↔ Links K x w
  have one (s : X → Prop) (x y : X) (hx : fits s x) (hy : fits s y) : x=y :=
    stable x y (r.thin (fun w => (hx w).symm.trans (hy w)))
  refine ⟨fun s => choose ⟨fits s.val,s.property.imp fun x hx =>
    ⟨hx,fun y hy => one _ y x hy hx⟩⟩,?_⟩
  intro s x hx
  exact one _ _ x (h ⟨fits s.val,x,hx,fun y hy => one _ y x hy hx⟩) hx

/- The reverse of a twin comparison is a twin comparison. The uniform
   description of its unique partner therefore squares to the identity. -/
theorem read_twin (r : ReturnsAt K e f o) (d : ReadRows (Links K)) :
    TwinRepresentative (Links K) e f := by
  have p := r.spine
  obtain ⟨stable,choose,h⟩ := (read_iff r).mp d
  have one {x y z : X} (a : Twin (Links K) e f x y) (b : Twin (Links K) e f x z) : y=z :=
    stable _ _ (p.thin (a.same p b))
  have unique (x : X) :
      ∃ y, Twin (Links K) e f x y ∧ ∀ z, Twin (Links K) e f x z → z=y := by
    obtain ⟨y,t⟩ := twin_total p x
    exact ⟨y,t,fun _ u => one u t⟩
  let J (x : X) := choose ⟨Twin (Links K) e f x,unique x⟩
  have pair (x : X) : Twin (Links K) e f x (J x) := h ⟨_,unique x⟩
  have twice (x : X) : J (J x)=x := one (pair (J x)) ((pair x).reverse p)
  have fixed : Twin (Links K) e f f f :=
    ⟨_,_,_,_,p.incidence.mark p.origin,p.incidence.mark p.origin,adjoint_zero p,adjoint_unit p⟩
  exact ⟨J,fun {x y} eq => (twice x).symm.trans ((congrArg J eq).trans (twice y)),
    fun y => ⟨J y,twice y⟩,one (pair f) fixed,pair⟩

#print axioms ReadRows
#print axioms Describe
#print axioms read_iff
#print axioms read_twin

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
