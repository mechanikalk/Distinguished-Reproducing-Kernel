import BinaryInput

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

namespace Binary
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

/- A report at a nonzero point gives a script whose limiting value
   either is that point or is incident with it on the same axis. -/
theorem observe_axis (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (x : X) (rx : Radial (Links K) e x) (nx : x≠o) :
    ∃ U z, Driven.Script (Links K) e U ∧ Intersects (Links K) e U z ∧
      Radial (Links K) e z ∧ (z=x ∨ Links K z x) := by
  obtain ⟨U,s,⟨a,b,l,p,ab⟩,test⟩ := Repeat.at_axis h ((r.spine.aligned_axis x).mpr rx)
  have ra := (r.spine.aligned_axis a).mp (Repeat.at_orbit s l).aligned
  refine ⟨U,a,s,(unit_at r ra (survives_unit r l).1).mp l,ra,?_⟩
  rcases test a b l p ab with eq|eq|eq
  · exact .inl eq
  · exact .inr (eq ▸ ab)
  exact (nx eq).elim

/- The converse constructs a report in place. The only possible
   second endpoint is the unique axial neighbour of the first. -/
theorem observe_report (r : ReturnsAt K e f o) (h : Complete (Links K) e o)
    (x : X) (rx : Radial (Links K) e x) (nx : x≠o) : Repeat.Report K e o x := by
  have p := r.spine
  have d := r.source.diagonal.tests
  obtain ⟨U,z,s,hit,rz,view⟩ := h.2 x rx nx
  have nz : ¬ Origin (Links K) z := by
    intro zero
    rcases view with eq|edge
    · exact nx (eq.symm.trans (p.pin zero))
    exact zero x edge
  obtain ⟨b,rb,t⟩ := Marks.total d rz
  have zb := t.resolve_right (fun q => nz q.1)
  have pb := (r.1.2.2.1.1 b ((p.aligned_axis b).mpr rb)).resolve_left
    (fun eq => p.origin z (links_swap (eq ▸ zb)))
  refine ⟨U,s,⟨z,b,(unit_at r rz nz).mpr hit,pb,zb⟩,?_⟩
  intro a y l py ay
  have ra := (p.aligned_axis a).mp (Repeat.at_orbit s l).aligned
  obtain ⟨_,_,single⟩ := h.1 U s
  have eq := (single a ((unit_at r ra (survives_unit r l).1).mp l)).trans (single z hit).symm
  rcases view with eqx|edge
  · exact .inl (eq.trans eqx)
  exact .inr (.inl (Marks.unique d rz ((p.aligned_axis y).mp py.aligned) rx
    (.inl (eq ▸ ay)) (.inl edge)))

theorem make_reports (r : ReturnsAt K e f o) (h : Complete (Links K) e o) :
    Repeat.Reports K e o := by
  have report (v : X) (av : Aligned (Links K) e v) : Repeat.Report K e o v := by
    rcases r.1.2.2.1.1 v av with eq|pv
    · obtain ⟨U,s,ends,_⟩ := observe_report r h e (.inl rfl)
        (fun eq => r.spine.unit (eq.symm ▸ r.spine.origin))
      exact ⟨U,s,ends,fun _ _ _ _ _ => .inr (.inr eq)⟩
    exact observe_report r h v ((r.spine.aligned_axis v).mp av)
      (fun eq => pv.live r.spine.unit (eq.symm ▸ r.spine.origin))
  intro x
  rcases align_cases r e x with al|no
  · have id : Transport K Eq := by
      refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
      rintro _ _ _ _ rfl rfl _
      exact Iff.rfl
    exact ⟨x,Eq,id,rfl,fun _ => rfl,report x al⟩
  obtain ⟨v,⟨D,t,xv⟩,al⟩ := r.1.2.2.2.1 x
  exact ⟨v,D,t,xv,fun a => (no a).elim,report v al⟩

theorem reports_iff (r : ReturnsAt K e f o) :
    Repeat.Law K e f o ↔ Complete (Links K) e o := by
  constructor
  · intro law
    refine ⟨?_,observe_axis r law.1⟩
    intro U s
    obtain ⟨z,hz,_,one⟩ := Repeat.hits law s
    exact ⟨z,hz,one⟩
  intro h
  have b := make_reports r h
  refine (Repeat.criterion K).mpr ⟨r,b,(Repeat.fixed_hits r b).mpr ?_⟩
  intro U s
  obtain ⟨z,hz,_⟩ := h.1 U s
  exact ⟨z,hz⟩

#print axioms observe_axis
#print axioms observe_report
#print axioms make_reports
#print axioms reports_iff

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
