import ContactLiftPrint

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
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Each emitted point is accompanied by a partner. The program emits
   both components together, retaining the original marked indices. -/
def PairedLive (Q : X → X → Prop) (e f : X) (U : X → X → Prop) :=
  ∃ (Z : Type) (init : Z) (next : Z → Z) (emit : Z → Flag Q e f),
    ∀ n, Mark Q e n → ∀ x, U n x ↔
      ∃ z, Projective.RecGraph Q e init (fun _ a b => next a=b) n z ∧ (emit z).point=x

theorem paired_live (v : PairedLive Q e f U) : Basis.Live Q e U := by
  obtain ⟨Z,init,next,emit,run⟩ := v
  exact ⟨Z,init,next,fun z => (emit z).point,run⟩

theorem paired_of_twin (t : TwinRepresentative Q e f) (v : Basis.Live Q e U) :
    PairedLive Q e f U := by
  obtain ⟨r,_,_,_,pair⟩ := t
  obtain ⟨Z,init,next,emit,run⟩ := v
  exact ⟨Z,init,next,fun z => ⟨emit z,r (emit z),pair (emit z)⟩,run⟩

/- Lifting a graph only needs equality in the fibre above each
   emitted point. Those fibres are singletons on the marked ray. -/
theorem lift_paired_iff (p : Spine Q e f o) {V : Flag Q e f → Flag Q e f → Prop}
    (uv : ∀ n x : Flag Q e f, V n x ↔ U n.point x.point)
    (axis : ∀ n x, Mark Q e n → U n x → Radial Q e x) :
    Basis.Live (FlagPlane Q e f) (east p) V ↔ PairedLive Q e f U := by
  have lft := flag_lift p
  have mark := lift_mark_iff lft p (ae:=east p) rfl
  constructor
  · rintro ⟨Z,init,next,emit,run⟩
    refine ⟨Z,init,next,emit,?_⟩
    intro n mn x
    obtain ⟨k,rfl⟩ := lft.onto n
    obtain ⟨y,rfl⟩ := lft.onto x
    have step := lift_rec_iff lft p (ae:=east p) rfl init (fun _ a b => next a=b) k
    constructor
    · intro u
      obtain ⟨z,path,eq⟩ := (run k ((mark k).mpr mn) y).mp ((uv k y).mpr u)
      exact ⟨z,(step z).mp path,congrArg Flag.point eq⟩
    · rintro ⟨z,path,eq⟩
      have val := (run k ((mark k).mpr mn) (emit z)).mpr ⟨z,(step z).mpr path,rfl⟩
      exact eq ▸ (uv k (emit z)).mp val
  rintro ⟨Z,init,next,emit,run⟩
  refine ⟨Z,init,next,emit,?_⟩
  intro k mk y
  have mn := (mark k).mp mk
  have step := lift_rec_iff lft p (ae:=east p) rfl init (fun _ a b => next a=b) k
  constructor
  · intro v
    have u := (uv k y).mp v
    obtain ⟨z,path,eq⟩ := (run k.point mn y.point).mp u
    exact ⟨z,(step z).mpr path,(lft.single (axis _ _ mn u) eq.symm).symm⟩
  · rintro ⟨z,path,eq⟩
    exact (uv k y).mpr ((run k.point mn y.point).mpr ⟨z,(step z).mp path,congrArg Flag.point eq⟩)

#print axioms PairedLive
#print axioms paired_live
#print axioms paired_of_twin
#print axioms lift_paired_iff

end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

