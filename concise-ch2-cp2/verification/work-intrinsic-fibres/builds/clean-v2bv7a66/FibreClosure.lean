import FibreFrame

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

/- The three columns belong to the original table. Each probe is
   self-paired, so reading its partner costs no further column. -/
theorem three_columns (w : FrameTest K e f o) :
    let P := Links K
    let p := w.1.diagonal.tests.1.geometry.spine
    let R := FlagPlane P e f
    let T := Table K (Flag.point (Q:=P) (e:=e) (f:=f))
    ∃ j a b c, RealizesKernel R (east p) (north p) j T ∧
      NegativeProbe R (east p) (north p) j (coef 0) a ∧
      NegativeProbe R (east p) (north p) j (coef 1) b ∧
      NegativeProbe R (east p) (north p) j (coef 2) c ∧
      a.partner = a.point ∧ b.partner = b.point ∧ c.partner = c.point ∧
      (Probes.Reads K a.point → Probes.Reads K b.point → Probes.Reads K c.point →
        Basis.Full R (east p) (north p) j ∧ Flow.ClosedTable T) := by
  intro P p R T
  have d := w.1.diagonal.tests
  have r := (frame_returns.mp w).1
  obtain ⟨_,whole,j,h⟩ := paired_realization w
  obtain ⟨a,b,c,ha,hb,hc,close⟩ := three_probes_suffice whole h
  have ea := probe_partner d h.1 ha
  have eb := probe_partner d h.1 hb
  have ec := probe_partner d h.1 hc
  have read (x : Flag P e f) (self : x.partner=x.point) (col : Probes.Reads K x.point) :
      Probes.Reads T x := flag_reads_pair r x col (self.symm ▸ col)
  refine ⟨j,a,b,c,h,ha,hb,hc,ea,eb,ec,?_⟩
  intro l m n
  exact close (read a ea l) (read b eb m) (read c ec n)

theorem readable_full (w : FrameTest K e f o) (read : ∀ y, Probes.Reads K y) :
    let P := Links K
    let p := w.1.diagonal.tests.1.geometry.spine
    let R := FlagPlane P e f
    let T := Table K (Flag.point (Q:=P) (e:=e) (f:=f))
    Conditions K e f o ∧ Flow.ClosedTable T ∧
    ∃ j, Basis.Full R (east p) (north p) j ∧ RealizesKernel R (east p) (north p) j T := by
  intro P p R T
  obtain ⟨j,a,b,c,g,_,_,_,_,_,_,step⟩ := three_columns w
  obtain ⟨full,ct⟩ := step (read _) (read _) (read _)
  have r := (frame_returns.mp w).1
  exact ⟨conditions_iff.mpr ⟨w.1.diagonal.tests,exact_graph r (fun _ _ => Iff.rfl),j,full⟩,ct,j,full,g⟩

theorem conditions_frame (w : Conditions K e f o) : FrameTest K e f o := by
  obtain ⟨d,_,j,b⟩ := conditions_iff.mp w
  exact ⟨w.1,w.2.1,w.2.2.1,(meets_iff d).mpr ⟨j,b.intrinsic.inputs⟩⟩

theorem readable_iff (read : ∀ y, Probes.Reads K y) :
    FrameTest K e f o ↔ Conditions K e f o :=
  ⟨fun w => (readable_full w read).1,conditions_frame⟩

theorem function_iff (F : X → X → X) :
    let K := Entries F
    let P := Links K
    OrbitSource K e f o ∧ HasReturn P K e f o ∧ Meets P e f ↔ Conditions K e f o := by
  intro K P
  apply Iff.trans _ (readable_iff (entries_read F))
  constructor
  · rintro ⟨s,t,u⟩
    exact ⟨s,t,fun _ _ a b => Eq.trans (Eq.symm a) b,u⟩
  rintro ⟨s,t,_,u⟩
  exact ⟨s,t,u⟩

#print axioms three_columns
#print axioms readable_full
#print axioms conditions_frame
#print axioms readable_iff
#print axioms function_iff
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
