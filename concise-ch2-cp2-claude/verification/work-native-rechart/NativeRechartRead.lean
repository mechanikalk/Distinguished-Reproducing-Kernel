import NativeRechartLocal

/-! Either projective Gram reading supplies contact for the chart construction. All coordinate marks are bound internally. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ChartProjects (K A : X → X → X → Prop) :=
  ∃ e f o, ((∀ a b, ConstantRow K a b ↔ a=o ∧ b=e) ∧
    ChartTest (Touches K o) e f o) ∧ MotionGraph (Touches K o) e f o A

def ChartFrame (A : X → X → X → Prop) (e f o : X) :=
  (∀ u, Flow.UnitMark A u ↔ u=e) ∧ ChartTest (Flow.Contact A) e f o

def ChartRead (A : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ e f o, ChartFrame A e f o ∧ op (Flow.Contact A) e f o x y z

def ChartInverse (A : X → X → X → Prop) (x y : X) :=
  ∃ e f o, ChartFrame A e f o ∧ CentreMul (Flow.Contact A) e f o x y e

def ChartReturn (A : X → X → X → Prop) :=
  Agree A (ChartRead A MotionQ) ∨ Agree A (ChartRead A MotionT)


theorem chart_projects : ChartProjects K A ↔ Projects K A :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (and_congr Iff.rfl (chart_test.trans self_frame.symm)) Iff.rfl

theorem chart_frame : ChartFrame A e f o ↔ ReadingFrame A e f o :=
  and_congr Iff.rfl (chart_test.trans self_frame.symm)

theorem chart_read (A : X → X → X → Prop) (op : (X → X → Prop) → X → X → X → X → X → X → Prop) :
    Agree (ChartRead A op) (FromCells A op) :=
  fun _ _ _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr chart_frame Iff.rfl

theorem chart_inv (A : X → X → X → Prop) (x y : X) : ChartInverse A x y ↔ CellInverse A x y :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr chart_frame Iff.rfl

theorem chart_return : ChartReturn A ↔ CellReturn A := by
  have side (op : (X → X → Prop) → X → X → X → X → X → X → Prop) :
      Agree A (ChartRead A op) ↔ Agree A (FromCells A op) :=
    ⟨fun h x y z => (h x y z).trans (chart_read _ _ x y z),
     fun h x y z => (h x y z).trans (chart_read _ _ x y z).symm⟩
  exact or_congr (side _) (side _)

theorem chart_read_change (A : X → X → X → Prop) {op alt : (X → X → Prop) → X → X → X → X → X → X → Prop}
    (k : ∀ {Q : X → X → Prop} {a b c}, ChartTest Q a b c → Agree (op Q a b c) (alt Q a b c)) :
    Agree (ChartRead A op) (FromCells A alt) := by
  intro x y z
  refine Iff.trans ?_ (chart_read _ _ _ _ _)
  exact ⟨fun ⟨_,_,_,h,v⟩ => ⟨_,_,_,h,(k h.2 _ _ _).mp v⟩,
    fun ⟨_,_,_,h,v⟩ => ⟨_,_,_,h,(k h.2 _ _ _).mpr v⟩⟩

theorem read_volume (A : X → X → X → Prop) :
    Agree (ChartRead A ChartVolume) (FromCells A MovementCell) :=
  chart_read_change A fun t => chart_graphs t

theorem read_partner (A : X → X → X → Prop) :
    Agree (ChartRead A ChartPartner) (FromCells A PartnerCell) :=
  chart_read_change A fun t x y z =>
    (chart_partner t x y z).trans (partner_cell t.1.spine _ _ _).symm

#print axioms ChartProjects
#print axioms ChartFrame
#print axioms ChartRead
#print axioms ChartInverse
#print axioms ChartReturn
#print axioms chart_projects
#print axioms chart_frame
#print axioms chart_read
#print axioms chart_inv
#print axioms chart_return
#print axioms chart_read_change
#print axioms read_volume
#print axioms read_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
