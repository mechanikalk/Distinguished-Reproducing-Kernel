import NativeWholeUniform

/-! A single contact test suffices. The slide chooses the point tested against the unit, and the regenerated edge has no specified label. -/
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

variable {h : X}

def ColumnClosure (Q : X → X → Prop) (e f o : X) :=
  let K := Recompute Q (ProbeSymmetry Q) e f o
  IncidenceSite Q e f o ∧ Populated K ∧ ∀ x, KernelEdges K x e → Q x e

def OneClosure (Q : X → X → Prop) (e f o : X) :=
  let K := Recompute Q (ProbeSymmetry Q) e f o
  IncidenceSite Q e f o ∧ Populated K ∧
    ∃ M x, Slide Q f M ∧ M o e ∧ M x o ∧ (KernelEdges K x e → Q x e)

theorem ColumnClosure.one (g : ColumnClosure Q e f o) : OneClosure Q e f o := by
  obtain ⟨_,_,_,_,_,_,⟨_,M,_,_,m,me,_⟩,_⟩ := g.2.1
  obtain ⟨x,mx⟩ := m.onto o
  exact ⟨g.1,g.2.1,M,x,m,me,mx,g.2.2 x⟩

theorem OneClosure.spine (g : OneClosure Q e f o) : Spine Q e f o := by
  obtain ⟨site,⟨a,b,c,k⟩,M,x,m,me,_,edge⟩ := g
  have loose := site.loose m me
  apply loose.spine
  intro he
  have all := loose.collapse he
  have row (v : X) : ConstantRow (Recompute Q (ProbeSymmetry Q) e f o) v o := by
    intro w
    rw [all v,all w]
    rw [all a,all b,all c] at k
    exact k
  exact loose.1 e (all x ▸ edge ⟨o,o,row x e,row o⟩)

theorem slide_computed (p : Spine Q e f o) (g : Populated (Recompute Q (ProbeSymmetry Q) e f o))
    {M : X → X → Prop} (m : Slide Q f M) (me : M o e) (mx : M x o) :
    KernelEdges (Recompute Q (ProbeSymmetry Q) e f o) x e := by
  obtain ⟨_,_,_,h,t,_,tick,stop,_,track⟩ := g
  rcases track.last with init|⟨_,w,prev,_,step⟩
  · have row (v : X) : ConstantRow (Recompute Q (ProbeSymmetry Q) e f o) v e := by
      intro y
      obtain ⟨b,r⟩ := entry_total p v y
      exact ⟨h,e,b,tick,init.2 ▸ stop,r,.start⟩
    exact ⟨e,e,row x e,row e⟩
  have positive : PositiveTrack Q e f o h t :=
    ⟨w,prev (fun _ y => PanelTrack Q e f o h h y y) .start
      (fun _ _ _ _ p _ s => p.step s s),step⟩
  have stay := panel_left p (p.unit_left (show Radial Q e e from .inl rfl))
  have row : ConstantRow (Recompute Q (ProbeSymmetry Q) e f o) o e :=
    fun y => ⟨h,t,e,tick,stop,(shift_entry p o y e).mpr (p.origin_form y),
      positive.loops stay stay⟩
  have rx := (p.low x).mpr (flip (m.along mx))
  have entry : ShiftEntry Q e f o x e o := ⟨x,M,rx,fun _ _ => Iff.rfl,m,me,mx⟩
  exact ⟨o,e,⟨h,t,o,tick,stop,entry,positive.zero p⟩,row⟩

theorem OneClosure.anchor (g : OneClosure Q e f o) : Anchor Q e := by
  have p := g.spine
  obtain ⟨M,x,m,me,mx,edge⟩ := g.2.2
  exact ⟨o,x,p.origin,(p.low x).mpr (flip (m.along mx)),
    negate_reverse p (along_adds p p.upright (slide_relation m) me mx),
    edge (slide_computed p g.2.1 m me mx)⟩

theorem no_initial_return (p : Spine Q e f o) (a : Anchor Q e)
    (tick : ShiftEntry Q e f o e e h) : ¬ CommonReturn Q (ProbeSymmetry Q) e f o e := by
  intro g
  have walk := (return_to_iff p a).mp (g h e tick .start)
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨_,_,last,step,first⟩ := (exhaustion_factors p a two).mp walk
  obtain rfl := p.incidence.rays.single first (p.unit_right two.1)
  have mh := mark_add p (depth_unit p) (depth_unit p) two
  exact marked_double_ne_unit p (no_return p a) two (mark_mul p mh mh step)
    (p.associate step step last)

theorem OneClosure.tests (g : OneClosure Q e f o) : DualTests Q e f o := by
  obtain ⟨_,_,_,h,t,_,tick,test,_,run⟩ := g.2.1
  have p := g.spine
  have a := g.anchor
  have positive : PositiveTrack Q e f o h t := by
    rcases run.last with init|⟨_,w,prev,_,step⟩
    · exact (no_initial_return p a tick (init.2 ▸ test)).elim
    exact ⟨w,prev (fun _ y => PanelTrack Q e f o h h y y) .start
      (fun _ _ _ _ p _ s => p.step s s),step⟩
  exact ⟨plane_tests (spine_geometry p a),
    (dilation_abelian p a).mpr (uniform_product p a tick positive test)⟩

theorem ColumnClosure.tests (g : ColumnClosure Q e f o) : DualTests Q e f o :=
  g.one.tests

#print axioms ColumnClosure
#print axioms OneClosure
#print axioms ColumnClosure.one
#print axioms OneClosure.spine
#print axioms slide_computed
#print axioms OneClosure.anchor
#print axioms no_initial_return
#print axioms OneClosure.tests
#print axioms ColumnClosure.tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
