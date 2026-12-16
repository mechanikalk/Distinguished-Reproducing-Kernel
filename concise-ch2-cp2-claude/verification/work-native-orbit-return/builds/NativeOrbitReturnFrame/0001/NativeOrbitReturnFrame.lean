import NativeOrbitReturnAxis

/-! No marked origin, fixed label, stable swap or prescribed movement enters the test. For the original reader it is necessary and sufficient. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {B : X → Prop}

def ProbeFrame (K : X → X → X → Prop) (e f o : X) :=
  Contrast K ∧ AxisCover K e o ∧ RawOrient K e ∧ RawSwap K e f

def OrbitCriteria (K : X → X → X → Prop) (e f o : X) :=
  ProbeFrame K e f o ∧ OrbitSeparated K e ∧ OrbitEquation K e f o

theorem ProbeFrame.motions (p : ProbeFrame K e f o) (g : PathEquation K e f o B) :
    Orient K e ∧ StableSwap K e f :=
  ⟨p.2.2.1.lift g (p.1.addresses g),p.2.2.2.lift g (p.1.addresses g)⟩

theorem ProbeFrame.origin_row (p : ProbeFrame K e f o) (g : PathEquation K e f o B) :
    Origin (Links K) o ∧ ConstantRow K o e := by
  obtain ⟨a,sw⟩ := p.motions g
  have h := g.productive.mp p.1.populated
  exact ⟨g.isolated h p.2.1 a sw.table p.1.2,g.row h p.2.1 a sw.table p.1.2⟩

theorem ProbeFrame.active (p : ProbeFrame K e f o) (g : PathEquation K e f o B) :
    ¬ Origin (Links K) e := by
  obtain ⟨ho,row⟩ := p.origin_row g
  intro he
  have r : SameRow (Links K) o e := fun t =>
    ⟨fun h => (ho t h).elim,fun h => (he t h).elim⟩
  exact ho e (.inl ⟨e,e,row e,(action_tag g.rows r).mp row⟩)

theorem ProbeFrame.axis (p : ProbeFrame K e f o) (g : PathEquation K e f o B)
    (sep : OrbitSeparated K e) (thin : Thin (Links K)) : AxisOrbit K e o := by
  refine ⟨p.2.1,?_⟩
  intro x y u v
  obtain ⟨a,r,row⟩ := Partner.aligned (pair_then (pair_back u) v)
  have va := pair_then v (pair_back (g.row_pair row))
  exact sep a y va v (thin row) ▸ r

theorem ProbeFrame.trial (p : ProbeFrame K e f o) (g : PathEquation K e f o B)
    (sep : OrbitSeparated K e) (thin : Thin (Links K)) : Trial K e f o :=
  ⟨(p.origin_row g).2,(p.origin_row g).1,p.axis g sep thin,p.motions g⟩

theorem orbit_criteria_iff : OrbitCriteria K e f o ↔ ReturnsAt K e f o := by
  constructor
  · rintro ⟨p,sep,g⟩
    exact ⟨p.trial (B:=JointStop K e f o) g sep (g.thin (g.productive.mp p.1.populated)),g⟩
  intro r
  exact ⟨⟨r.contrast,r.1.2.2.1.1,r.rawOrient,r.rawSwap⟩,r.orbitSeparated,r.2⟩

theorem orbit_all : WholeComparison K ↔ ∃ e f o, OrbitCriteria K e f o :=
  comparison_one.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    orbit_criteria_iff.symm)

#print axioms ProbeFrame
#print axioms OrbitCriteria
#print axioms ProbeFrame.motions
#print axioms ProbeFrame.origin_row
#print axioms ProbeFrame.active
#print axioms ProbeFrame.axis
#print axioms ProbeFrame.trial
#print axioms orbit_criteria_iff
#print axioms orbit_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
