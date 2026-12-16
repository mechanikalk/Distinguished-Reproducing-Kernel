import ContactEntry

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

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

section
variable {π : Y → X} {ae : Y}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o) (ea : π ae=e)
include lft sp ea

theorem lift_radius_iff (j a : Y) :
    Continuity.Radius (Pull Q π) ae j a ↔ Continuity.Radius Q e (π j) (π a) := by
  obtain ⟨_,fb⟩ := lft.onto f
  obtain ⟨_,oc⟩ := lft.onto o
  exact lft.witness fun k => and_congr (lift_step_iff lft sp ea j k) (lft.inverse sp ea fb oc)

/- Membership in the first ball puts the intermediate point on the
   marked ray. This suffices to lift equality in the second ball. -/
theorem lift_balls_iff (u v x a : Y) (ru : Radial Q e (π u)) :
    Flow.Ball (Pull Q π) ae u v a ∧ Flow.Ball (Pull Q π) ae v x a ↔
      Flow.Ball Q e (π u) (π v) (π a) ∧ Flow.Ball Q e (π v) (π x) (π a) := by
  have first := lift_ball_iff lft sp ea u v a ru
  have radial (b : Flow.Ball Q e (π u) (π v) (π a)) : Radial Q e (π v) := by
    rcases b with eq|⟨_,_,_,_,sub,_⟩
    · exact eq ▸ ru
    exact sub.1
  have second (b : Flow.Ball Q e (π u) (π v) (π a)) := lift_ball_iff lft sp ea v x a (radial b)
  exact ⟨fun ⟨b,c⟩ => ⟨first.mp b,(second (first.mp b)).mp c⟩,
    fun ⟨b,c⟩ => ⟨first.mpr b,(second b).mpr c⟩⟩

theorem lift_intersects_iff {V : Y → Y → Prop}
    (uv : ∀ n x, V n x ↔ U (π n) (π x))
    (axis : ∀ n x, Mark Q e n → U n x → Radial Q e x) (z : Y) :
    Intersects (Pull Q π) ae V z ↔ Intersects Q e U (π z) := by
  have mark := lift_mark_iff lft sp ea
  have meet (j u : Y) (mj : Mark Q e (π j)) (v : U (π j) (π u)) :
      (∃ a y, Continuity.Radius (Pull Q π) ae j a ∧
        Flow.Ball (Pull Q π) ae u y a ∧ Flow.Ball (Pull Q π) ae y z a) ↔
      ∃ a y, Continuity.Radius Q e (π j) a ∧ Flow.Ball Q e (π u) y a ∧ Flow.Ball Q e y (π z) a :=
    lft.witness fun a => lft.witness fun y => and_congr (lift_radius_iff lft sp ea j a)
      (lift_balls_iff lft sp ea u y z a (axis _ _ mj v))
  constructor
  · intro hit n mn x ux
    obtain ⟨j,rfl⟩ := lft.onto n
    obtain ⟨u,rfl⟩ := lft.onto x
    exact (meet j u mn ux).mp (hit j ((mark j).mpr mn) u ((uv j u).mpr ux))
  intro hit j mj u v
  have mn := (mark j).mp mj
  have ux := (uv j u).mp v
  exact (meet j u mn ux).mpr (hit _ mn _ ux)
end

/- The live paired outputs supply an actual run on the flags. Both
   observations and intersection tests descend along the same projection. -/
theorem paired_intersects (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (gi : Generator Q e i) (pr : Printed Q e i U) (speed : FastGraph Q e U)
    (live : PairedLive Q e f U) : Readings.Observed Q e A U x ↔ Intersects Q e U x := by
  have h := d.1.geometry
  have p := h.spine
  have lft := flag_lift p
  have df := flag_tests d
  let P := FlagPlane Q e f
  have gf : RowGraph P (east p) (north p) (center p)
      (RowQuadrance P (east p) (north p) (center p)) := .inl fun _ _ _ => Iff.rfl
  obtain ⟨j,rfl⟩ := lft.onto i
  obtain ⟨z,rfl⟩ := lft.onto x
  obtain ⟨_,ai,_⟩ := generator_phase p h.anchor (dilation_order p h.anchor d.2) gi
  have ri := ai.radial
  have axis : ∀ n x, Mark Q e n → U n x → Radial Q e x :=
    fun _ _ _ v => printed_radial p ri pr v
  let V : Flag Q e f → Flag Q e f → Prop := Pull U Flag.point
  have uv : ∀ n x, V n x ↔ U n.point x.point := fun _ _ => Iff.rfl
  have src : Source P (east p) V :=
    ⟨⟨j,(flag_generator_iff d df j).mpr gi,lift_printed lft p (ae:=east p) (ai:=j) rfl ri pr⟩,
      (lift_fast_iff lft p (ae:=east p) rfl uv).mpr speed,(lift_paired_iff p uv axis).mpr live⟩
  have hf := df.1.geometry
  have ab : Abelian P (east p) (north p) := dilation_order hf.spine hf.anchor df.2
  exact (flag_observed_iff d df g gf uv z).symm.trans
    ((Readings.observed_iff hf gf ab (twin_mobile df (flag_twin d)) src).trans
      (lift_intersects_iff lft p (ae:=east p) rfl uv axis z))

#print axioms lift_radius_iff
#print axioms lift_balls_iff
#print axioms lift_intersects_iff
#print axioms paired_intersects
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
