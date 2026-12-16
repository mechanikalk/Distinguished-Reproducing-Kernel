import NativePencilOrbitPlane

/-! A parallel motion fixing the origin acts by multiplication on the first line. A single marked relabelling realizes a contact there for each nonzero axial input. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Grid Same Corner)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z w o a b : X}
variable {K : X → X → X → Prop}

open NativeIncidencePlane (Times)
variable {M : X → X → Prop} {v : X}

def Contact (Q : X → X → Prop) (e f : X) :=
  ∃ r : Relabel Q Q, r.send e=e ∧ r.send f=f ∧
    ∀ x, Radial Q e x → ¬ Origin Q x →
      ∃ M a v, Generation.Parallel Q M ∧ (∃ o, Origin Q o ∧ M o o) ∧
        M e a ∧ M (r.send x) v ∧ Q a x ∧ Q e v

theorem Spine.parallel_axis (p : Spine Q e f o) (m : Generation.Parallel Q M) (mo : M o o)
    (rx : Radial Q e x) (mx : M x v) : Radial Q e v :=
  (p.low v).mpr ((m.compare p.upright mo mx).mp ((p.low x).mp rx))

theorem Spine.parallel_product (p : Spine Q e f o) (m : Generation.Parallel Q M)
    (mo : M o o) (ma : M e a) (rx : Radial Q e x) (mx : M x v) : Times Q e f a x v := by
  have h : ShiftFrame Q e f := ⟨p.frame,p.moves.shifts⟩
  have c : ColumnMap Q e f M := by
    refine ⟨m.total,⟨o,p.origin,mo⟩,?_⟩
    intro k _ _ _ _ col s l r
    have nk := col.elim (fun eq => eq.symm ▸ p.upright) h.column_nonzero
    exact (m.compare nk l r).mp s
  have ra := p.parallel_axis m mo (.inl rfl) ma
  have rv := p.parallel_axis m mo rx mx
  exact p.incidence.product p.moves (h.dilation p.sweep c)
    ⟨ra,a,ma,fun _ => Iff.rfl⟩ rx ⟨h.axis_chain rx rv,v,mx,fun _ => Iff.rfl⟩

theorem contact_of_planar (d : Planar Q e f) : Contact Q e f := by
  obtain ⟨o,ho⟩ := d.frame.origin
  have s := spine_of_planar d ho
  have g := planar_iff.mp d
  have p := (g.mobile ho).panel
  obtain ⟨r,re,rf,test⟩ := g.mirror
  refine ⟨r,re,rf,?_⟩
  intro x rx nx
  obtain ⟨a,ra,hit⟩ := p.moves.radial_hit p.reflection p.projection rx nx
  have ax := s.symmetric hit
  obtain ⟨M,_,m,hu,mu,ma⟩ := s.scale a ra (fun h => h _ ax)
  have mo : M o o := s.pin hu ▸ mu
  obtain ⟨v,mv⟩ := m.total (r.send x)
  have rr : Radial Q e (r.send x) := re ▸ (r.radial e x).mp rx
  have prod := s.parallel_product m mo ma rr mv
  obtain ⟨_,t,neg⟩ := (test x a rx ra).mp ax
  have rv := s.parallel_axis m mo rr mv
  exact ⟨M,a,v,m,⟨o,ho,mo⟩,ma,mv,ax,
    (anchor_edge s.incidence s.moves d.anchor rv).mpr (s.incidence.rays.single t prod ▸ neg)⟩

#print axioms Contact
#print axioms Spine.parallel_axis
#print axioms Spine.parallel_product
#print axioms contact_of_planar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
