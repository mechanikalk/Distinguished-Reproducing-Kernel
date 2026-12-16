import MarkEntry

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)
/- The two coordinates are radial, so equality of each coordinate can
   be tested even when equality of the original points cannot. -/
theorem nn_row (p : Spine Q e f o) (h : ¬ x≠y) : SameRow Q x y := by
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨c,d,gy⟩ := p.cover y
  have coords (s : x=y) : a=c ∧ b=d := by
    cases s
    exact p.incidence.coords p.moves gx gy (fun _ => Iff.rfl)
  obtain rfl := (axis_split p gx.1 gy.1).resolve_right (fun ne => h (fun s => ne (coords s).1))
  obtain rfl := (axis_split p gx.2.1 gy.2.1).resolve_right (fun ne => h (fun s => ne (coords s).2))
  exact p.labels gx gy

theorem twin_replace (p : Spine Q e f o) (t : Twin Q e f x y) (s : SameRow Q y z) :
    Twin Q e f x z := by
  obtain ⟨_,_,_,_,gx,gy,r,k⟩ := t
  obtain ⟨_,_,gz⟩ := p.cover z
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gy gz s
  exact ⟨_,_,_,_,gx,gz,r,k⟩

/- Two representatives of the same row can occur as partners over
   a single point. Thus the projection detects the entire obstruction. -/
theorem stable_iff_injective (p : Spine Q e f o) :
    StableEquality X ↔ ∀ u v : Flag Q e f, u.point=v.point → u=v := by
  constructor
  · rintro stable ⟨x,y,s⟩ ⟨z,w,t⟩ (eq : x=z)
    subst z
    obtain rfl := stable y w (p.thin (s.same p t))
    rfl
  intro inj x y h
  obtain ⟨z,t⟩ := twin_total p x
  have u := t.reverse p
  exact congrArg Flag.partner (inj ⟨z,x,u⟩ ⟨z,y,twin_replace p u (nn_row p h)⟩ rfl)

theorem stable_flag (p : Spine Q e f o) :
    StableEquality (Flag Q e f) ↔ StableEquality X := by
  constructor
  · intro stable
    exact (stable_iff_injective p).mpr (fun u v h => stable u v ((flag_lift p).thin h))
  intro stable u v h
  exact (stable_iff_injective p).mp stable u v
    (stable _ _ (fun ne => h (fun eq => ne (congrArg Flag.point eq))))

theorem stable_iff_section (p : Spine Q e f o) (σ : X → Flag Q e f)
    (sec : ∀ x, (σ x).point=x) :
    StableEquality X ↔ ∀ u : Flag Q e f, σ u.point=u := by
  apply (stable_iff_injective p).trans
  exact ⟨fun inj u => inj _ _ (sec _),fun fix u v eq =>
    (fix u).symm.trans ((congrArg σ eq).trans (fix v))⟩

#print axioms nn_row
#print axioms twin_replace
#print axioms stable_iff_injective
#print axioms stable_flag
#print axioms stable_iff_section
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
