import ReturnSubplaneForms


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem gp_measured (s : Start Q e f o) {sign : Bool}
    (a : Projective.metric Q e sign x y q u) : Projective.domain Q e sign x y := by
  obtain ⟨d,k,r,i,_⟩ := a
  have p := s.1.spine
  exact ⟨d,k,(live_factors p i p.unit).1⟩

/-- Carry the normalization, including the conjugated factor and
    the actual inverse on the domain of measurement. -/
theorem gp_measure (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y')
    (a : Projective.metric Q e sign x y q u) :
    ∃ v w, T q v ∧ T u w ∧ Projective.metric R E sign x' y' v w := by
  obtain ⟨d,dn,r,inv,a,af,b,ab,c,prod,last,diff⟩ := a
  obtain ⟨_,dd⟩ := gp_total m inv.1
  obtain ⟨_,rr⟩ := gp_total m inv.2.1
  obtain ⟨_,aa⟩ := gp_total m ab.1
  obtain ⟨_,bb⟩ := gp_total m ab.2.1
  obtain ⟨_,cc,k⟩ := gp_product s t m aa bb prod
  obtain ⟨w,uw,l⟩ := gp_product s t m cc rr last
  obtain ⟨v,qv⟩ := gp_total m diff.2.1
  exact ⟨v,w,qv,uw,_,(gp_denom s t m sign g j dd).mp dn,
    _,(gp_times s t m dd rr (gp_one m)).mp inv,_,(gp_form s t m sign g j aa).mp af,
    _,(gp_conjugate s t m aa bb).mp ab,_,k,l,(gp_plus s t m uw qv (gp_one m)).mp diff⟩

theorem gp_metric_range (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') :
    Projective.metric R E sign x' y' q' t' ↔
    ∃ a b, Projective.metric Q e sign x y a b ∧ T a q' ∧ T b t' := by
  constructor
  · intro hit
    have dom := gp_measured t hit
    obtain ⟨a,b,u,_⟩ := metric_on_domain s.1.spine s.from_contact
      ((gp_domain s t m sign g j).mpr dom)
    obtain ⟨v,w,av,bw,k⟩ := gp_measure s t m sign g j u
    obtain ⟨_,_,_,only⟩ := metric_on_domain t.1.spine t.from_contact dom
    obtain ⟨va,wb⟩ := only v w k
    obtain ⟨ca,db⟩ := only q' t' hit
    exact ⟨a,b,u,(va.trans ca.symm) ▸ av,(wb.trans db.symm) ▸ bw⟩
  rintro ⟨a,b,u,aq,bt⟩
  obtain ⟨v,w,av,bw,k⟩ := gp_measure s t m sign g j u
  exact (gp_single m av aq) ▸ (gp_single m bw bt) ▸ k

#print axioms gp_measured
#print axioms gp_measure
#print axioms gp_metric_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
