import ContactPulse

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

/- The printer is defined even if there is no silent point.
   A use of the rate condition already supplies a compatible sum.
   At that point the conditional spine theorem becomes available. -/
theorem zero_print (i : X) :
    Printed Q e i (fun n x => Mark Q e n ∧ Origin Q x) := by
  refine ⟨Unit,(),fun _ => (),fun _ => .zero,?_⟩
  intro n x
  have z : Projective.RecGraph Q e () (fun _ _ b => ()=b) n () ↔ Mark Q e n := by
    constructor
    · intro r S init next
      exact r (fun a _ => S a) init (fun a b _ _ h v _ => next a b h v)
    intro m R init next
    exact m (fun a => R a ()) init (fun a b h v => next a b () () h v rfl)
  constructor
  · rintro ⟨m,h⟩
    exact ⟨(),z.mpr m,h⟩
  rintro ⟨⟨⟩,m,h⟩
  exact ⟨z.mp m,h⟩

theorem zero_fast
    (ready : ∀ o, Origin Q o → ∀ A, ProbeSum Q A → Spine Q e f o) :
    FastGraph Q e (fun n x => Mark Q e n ∧ Origin Q x) := by
  rintro _ _ _ _ _ _ _ _ x y ⟨_,hx⟩ ⟨_,hy⟩ _ s
  obtain ⟨_,sum,_⟩ := s.2.2.2
  have p := ready x hx _ sum
  have eq := p.pin hy
  subst y
  exact same_near p (zero_axis hx) s.2.2.1

theorem zero_sum (ho : Origin Q o)
    (hit : Intersects Q e (fun n x => Mark Q e n ∧ Origin Q x) z) :
    ∃ A, ProbeSum Q A := by
  have m : Mark Q e o := fun _ init _ => init o ho
  obtain ⟨_,_,⟨_,s,_⟩,_⟩ := hit o m o ⟨m,ho⟩
  obtain ⟨_,sum,_⟩ := s.2.2.2
  exact ⟨_,sum⟩

/- No choice or double-negation elimination for points. At any edge
   out of z, every candidate origin would have to equal z. That
   precludes all samples, making *both* distinguished points hits. -/
theorem silent (ne : x≠y)
    (ready : ∀ o, Origin Q o → ∀ A, ProbeSum Q A → Spine Q e f o)
    (hit : Intersects Q e (fun n a => Mark Q e n ∧ Origin Q a) z)
    (one : ∀ w, Intersects Q e (fun n a => Mark Q e n ∧ Origin Q a) w → w=z) :
    Origin Q z := by
  intro k edge
  have no (u : X) (hu : Origin Q u) : False := by
    obtain ⟨A,t⟩ := zero_sum hu hit
    have p := ready u hu A t
    have same : u=z := by
      apply one
      rintro j m v ⟨mv,hv⟩
      obtain ⟨a,_,ra,_⟩ := hit j m v ⟨mv,hv⟩
      exact ⟨a,u,ra,.inl (p.pin hv),.inl rfl⟩
    exact hu k (same.symm ▸ edge)
  have every (w : X) : w=z :=
    one w fun _ _ _ v => (no _ v.2).elim
  exact ne ((every x).trans (every y).symm)

theorem recover_spine (ne : x≠y)
    (ready : ∀ o, Origin Q o → ∀ A, ProbeSum Q A → Spine Q e f o)
    (finish : ∀ U, Printed Q e i U → FastGraph Q e U →
      (∀ n a, U n a → Origin Q a) →
      ∃ z, Intersects Q e U z ∧ ∀ w, Intersects Q e U w → w=z) :
    ∃ o, Spine Q e f o := by
  obtain ⟨z,h,s⟩ := finish _ (zero_print i) (zero_fast ready) (fun _ _ v => v.2)
  have ho := silent ne ready h s
  obtain ⟨A,t⟩ := zero_sum ho h
  exact ⟨z,ready z ho A t⟩

#print axioms zero_print
#print axioms zero_fast
#print axioms zero_sum
#print axioms silent
#print axioms recover_spine

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
