import NativeCompleteDiagonal

/-! A run at the initial clock forces a second constant row and contradicts the origin. -/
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

def OpenRun (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop) (h t : X) :=
  let Q := KernelEdges K
  Slide Q f M ∧ M o e ∧ M e h ∧ PanelTrack Q e f o h h t t ∧
    ∀ x b, Radial Q e x → M x b → ∀ z, OriginReading K o x z ↔ PanelTrack Q e f o b h z t

def OpenTest (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Origin Q o ∧ (∀ {x y}, Q x y → Q y x) ∧ Thin Q ∧ TwoSections Q e f o ∧
    ExchangeAxes Q e f ∧ Sweep Q e ∧ Local K ∧ ∃ M h t, OpenRun K e f o M h t

theorem OpenTest.loose (g : OpenTest K e f o) : LoosePlane (KernelEdges K) e f o := by
  obtain ⟨ho,sy,thin,sec,ax,sw,_,_,_,_,m,me,_⟩ := g
  obtain ⟨_,k⟩ := m.onto o
  exact ⟨ho,sy,thin,sec,ax,sw,_,_,slide_relation m,me,k⟩

theorem OpenTest.not_initial (g : OpenTest K e f o)
    (r : OpenRun K e f o M h t) : t≠e := by
  rintro rfl
  have loose := g.loose
  obtain ⟨ho,_,_,_,_,_,locality,_⟩ := g
  obtain ⟨m,me,_,_,rule⟩ := r
  have row : ConstantRow K o t := (observed_origin locality ho).mp
    ((rule o t (zero_axis ho) me t).mpr .start)
  have live : ¬ Origin (KernelEdges K) t := by
    intro ht
    have eq := loose.collapse ht t
    exact ho _ ⟨t,t,row o,eq.symm ▸ row⟩
  have p := loose.spine live
  have probes := (ProjectiveBalance.local_iff p).mp locality
  have constant : ConstantRow K t t := by
    intro y
    obtain ⟨a,ra,pair,_⟩ := pair_value p t y
    obtain ⟨b,move⟩ := m.total a
    have obs := (rule a b ra move t).mpr .start
    exact (project_label p probes pair).mpr (obs.2 t row)
  exact ho t ⟨t,t,row t,constant⟩

theorem OpenTest.positive (g : OpenTest K e f o) (r : OpenRun K e f o M h t) :
    PositiveTrack (KernelEdges K) e f o h t := by
  rcases r.2.2.2.1.last with init|⟨_,v,prev,_,step⟩
  · exact (g.not_initial r init.1).elim
  exact ⟨v,prev (fun _ y => PanelTrack (KernelEdges K) e f o h h y y)
    .start (fun _ _ _ _ p _ m => p.step m m),step⟩

theorem OpenTest.restrict (g : OpenTest K e f o) (r : OpenRun K e f o M h t) :
    UnrestrictedRun K e f o M h t :=
  ⟨r.1,r.2.1,r.2.2.1,g.positive r,r.2.2.2.2⟩

theorem open_iff : OpenTest K e f o ↔ UnrestrictedTest K e f o := by
  constructor
  · intro g
    obtain ⟨ho,sy,thin,sec,ax,sw,l,M,h,t,r⟩ := id g
    exact ⟨ho,sy,thin,sec,ax,sw,l,M,h,t,g.restrict r⟩
  rintro ⟨ho,sy,thin,sec,ax,sw,l,M,h,t,m,me,mh,clock,rule⟩
  exact ⟨ho,sy,thin,sec,ax,sw,l,M,h,t,m,me,mh,clock.diagonal,rule⟩

#print axioms OpenRun
#print axioms OpenTest
#print axioms OpenTest.loose
#print axioms OpenTest.not_initial
#print axioms OpenTest.positive
#print axioms OpenTest.restrict
#print axioms open_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
