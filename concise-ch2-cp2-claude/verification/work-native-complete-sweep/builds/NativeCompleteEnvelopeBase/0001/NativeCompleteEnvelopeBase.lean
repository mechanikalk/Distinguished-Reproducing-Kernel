import NativeCompleteLength

/-! Only inclusion of the table edges into the supplied incidence is required. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M : X → X → Prop} {h : X}

def NearRun (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X)
    (M : X → X → Prop) (h t : X) :=
  Slide Q f M ∧ M o e ∧ M e h ∧ PanelTrack Q e f o h h t t ∧
    ∀ x b, Radial Q e x → M x b → ∀ z, OriginReading K o x z ↔ PanelTrack Q e f o b h z t

def NearTest (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  LoosePlane Q e f o ∧ (∀ x y, KernelEdges K x y → Q x y) ∧ PreservesProbes Q K ∧
    ∃ M h t, NearRun Q K e f o M h t

theorem near_observed (ho : Origin Q o) (keep : PreservesProbes Q K) :
    OriginReading K o o z ↔ ConstantRow K o z := by
  constructor
  · rintro ⟨⟨v,k⟩,label⟩ y
    have same : SameProbes Q o v o y := fun _ _ =>
      ⟨fun ⟨w,_,ow⟩ => (ho w ow).elim,fun ⟨w,_,ow⟩ => (ho w ow).elim⟩
    exact (keep o v o y same z).mp (label v k)
  exact fun row => ⟨⟨z,row⟩,fun v _ => row v⟩

theorem NearTest.active (g : NearTest Q K e f o) : ¬ Origin Q e := by
  intro he
  obtain ⟨loose,edge,keep,_,_,t,_,me,_,_,rule⟩ := g
  have init : t=e := (loose.collapse he t).trans (loose.collapse he e).symm
  have ho := loose.1
  have row : ConstantRow K o o := by
    apply (near_observed ho keep).mp
    apply (rule o e (zero_axis ho) me o).mpr
    rw [init,loose.collapse he e]
    exact .start
  exact ho o (edge o o ⟨o,o,row o,row⟩)

theorem NearTest.spine (g : NearTest Q K e f o) : Spine Q e f o :=
  g.1.spine g.active

theorem NearRun.not_initial (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t) :
    t≠e := by
  intro he
  subst t
  have p := g.spine
  have keep := g.2.2.1
  obtain ⟨m,me,_,_,rule⟩ := r
  have row : ConstantRow K o e := (near_observed p.origin keep).mp
    ((rule o e (zero_axis p.origin) me e).mpr .start)
  have constant : ConstantRow K e e := by
    intro y
    obtain ⟨a,ra,pair,_⟩ := pair_value p e y
    obtain ⟨b,move⟩ := m.total a
    have obs := (rule a b ra move e).mpr .start
    exact (project_label p keep pair).mpr (obs.2 e row)
  exact p.origin e (g.2.1 o e ⟨e,e,row e,constant⟩)

theorem NearRun.positive (g : NearTest Q K e f o) (r : NearRun Q K e f o M h t) :
    PositiveTrack Q e f o h t := by
  rcases r.2.2.2.1.last with init|⟨_,v,prev,_,step⟩
  · exact (r.not_initial g init.1).elim
  exact ⟨v,prev (fun _ y => PanelTrack Q e f o h h y y)
    .start (fun _ _ _ _ p _ m => p.step m m),step⟩

#print axioms NearRun
#print axioms NearTest
#print axioms near_observed
#print axioms NearTest.active
#print axioms NearTest.spine
#print axioms NearRun.not_initial
#print axioms NearRun.positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
