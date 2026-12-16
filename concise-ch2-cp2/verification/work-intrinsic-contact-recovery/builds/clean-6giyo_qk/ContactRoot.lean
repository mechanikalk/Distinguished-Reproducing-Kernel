import ContactAxis
import ContactLocal
import ContactSilent
import ContactBall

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

namespace Contact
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

/- The first test needs uniqueness only for the silent printer.
   The second needs existence only for graphs using 0 and 1.
   Neither coverage nor the phase reading i is used by a printer. -/
theorem calibrate (ne : a≠b)
    (frame : (∀ o, Origin Q o →
      (∀ x y, Same Q f o x → Q x y → Q y x) ∧ Thin Q ∧ TwoSections Q e f o ∧
        ExchangeAxes Q e f ∧ Sweep Q e))
    (d : Bridge Q Q D) (ray : ∀ {a b}, D a b → Radial Q a b)
    (ei : D e i) (iy : D i y) (edge : Q e y)
    (silence : ∀ U, Printed Q e i U → FastGraph Q e U →
      (∀ n x, U n x → Origin Q x) →
      ∃ z, Intersects Q e U z ∧ ∀ w, Intersects Q e U w → w=z)
    (two : ∀ U, Printed Q e i U → FastGraph Q e U →
      (∀ n x, U n x → Origin Q x ∨ x=e) → ∃ z, Intersects Q e U z) :
    ∃ o, Spine Q e f o ∧ Anchor Q e := by
  have ready (o : X) (ho : Origin Q o) : ∀ A, ProbeSum Q A → Spine Q e f o := by
    obtain ⟨sy,thin,sec,ax,sweep⟩ := frame o ho
    apply local_sum ho _ thin sec ax sweep (fun z => z y edge)
    intro x t h
    exact sy x t (fun u ru => ⟨fun v => (ho _ v).elim,fun v => (h u ru v).elim⟩)
  obtain ⟨o,p⟩ := recover_spine ne ready silence
  refine ⟨o,p,?_⟩
  rcases dichotomy p d ray ei iy edge with ee|anchor
  · obtain ⟨U,pr,fast,_,_,values,no⟩ := failure p ee i
    exact (no (two U pr fast fun n x v =>
      (values n x v).imp (fun (eq : x=o) => eq.symm ▸ p.origin) id)).elim
  exact anchor

/- There is no named origin or normalization in this input.
   Noncollapse is kept separate to check its precise role. -/
def Test (Q : X → X → Prop) (e f : X) :=
  (∀ o, Origin Q o →
      (∀ x y, Same Q f o x → Q x y → Q y x) ∧ Thin Q ∧ TwoSections Q e f o ∧
        ExchangeAxes Q e f ∧ Sweep Q e) ∧
  ∃ D i y, Bridge Q Q D ∧ (∀ {a b}, D a b → Radial Q a b) ∧
    D e i ∧ D i y ∧ Q e y ∧
    (∀ U, Printed Q e i U → FastGraph Q e U →
      ∃ z, Intersects Q e U z ∧ ∀ w, Intersects Q e U w → w=z) ∧
    ∀ x, Radial Q e x → ¬ Origin Q x → ∃ U z, Printed Q e i U ∧ FastGraph Q e U ∧
      Intersects Q e U z ∧ (z=x ∨ Q z x)

theorem reconstruct (h : Test Q e f) (ne : a≠b) :
    ∃ o, Binary.Law Q e f o := by
  obtain ⟨frame,D,i,y,d,ray,ei,iy,edge,finish,read⟩ := h
  obtain ⟨o,p,anc⟩ := calibrate ne frame d ray ei iy edge
    (fun U pr fast _ => finish U pr fast)
    (fun U pr fast _ => (finish U pr fast).imp fun _ pair => pair.1)
  exact ⟨o,plane_tests (spine_geometry p anc),D,i,y,d,ray,ei,iy,edge,finish,
    fun x rx nx => read x rx (fun z => nx (p.pin z))⟩

theorem forget (h : Binary.Law Q e f o) : Test Q e f := by
  obtain ⟨plane,D,i,y,d,ray,ei,iy,edge,finish,read⟩ := h
  have p := plane.geometry.spine
  refine ⟨?_,D,i,y,d,ray,ei,iy,edge,finish,
    fun x rx nx => read x rx (fun eq => nx (eq.symm ▸ p.origin))⟩
  intro u hu
  have eq := p.pin hu
  subst u
  exact ⟨fun _ _ _ => p.symmetric,p.thin,two_sections p,p.exchange,p.sweep⟩

#print axioms calibrate
#print axioms Test
#print axioms reconstruct
#print axioms forget

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
