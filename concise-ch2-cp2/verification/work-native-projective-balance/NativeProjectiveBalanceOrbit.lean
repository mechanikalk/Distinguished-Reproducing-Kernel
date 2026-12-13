import NativeProjectiveBalanceArithmetic

/-! No agreement on stored outputs is required. Reflection on one axis forces the incidence to return everywhere. One orbit in the result forces the compact datum. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Reflects (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, Radial (KernelEdges K) e x → KernelEdges (Walk K e f o) x e → KernelEdges K x e

def Stable (K : X → X → X → Prop) (e f o : X) :=
  Frame K e f o ∧ Reflects K e f o ∧ Reach (Walk K e f o) e o

theorem scan_walk (d : Frame K e f o) (s : Scan (KernelEdges K) e x y z) :
    Walk K e f o x y z := by
  have p := d.spine
  obtain ⟨_,r,g,_⟩ := pair_value p x y
  obtain ⟨_,b⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) r
  obtain ⟨_,j⟩ := p.product b.1 b.1
  obtain ⟨_,c⟩ := p.product (product_axis j) b.1
  obtain rfl := (scan_value p g b j c).mp s
  obtain ⟨_,_,_,two,sq,cu⟩ := diagonal_exists p
  exact ⟨_,_,d.test g,reached_cube d two sq cu b j c,(transfer_stop d two sq cu).mpr rfl⟩

theorem reflecting_anchor (d : Frame K e f o) (r : Reflects K e f o) :
    Anchor (KernelEdges K) e := by
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨a,s⟩ := m.solve p.origin (.inl rfl) (zero_axis p.origin)
  have ra := ((join_iff p).mpr s).2.1
  have oo := p.times_zero_left (zero_axis p.origin)
  have v := (scan_value p (p.unit_pair ra) s oo oo).mpr rfl
  exact ⟨_,a,p.origin,ra,((join_iff p).mpr (m.commute p.origin s)).2.2.2,
    r _ ra ⟨o,e,scan_walk d v,fun y => scan_walk d (scan_row p y)⟩⟩

theorem reflects_iff (d : Frame K e f o) :
    Reflects K e f o ↔ Equivalent (KernelEdges K) (KernelEdges (Walk K e f o)) := by
  refine ⟨fun r => ?_,fun g x _ => (g x e).mpr⟩
  have a := reflecting_anchor d r
  exact fun x y => (scan_edges d.spine a x y).trans ((walk_scan d a).edges x y).symm

theorem Stable.edges (h : Stable K e f o) :
    Equivalent (KernelEdges K) (KernelEdges (Walk K e f o)) :=
  (reflects_iff h.1).mp h.2.1

theorem Stable.fixed (h : Stable K e f o) : Fixed (Walk K e f o) e f o := by
  have p := h.1.spine
  have a := reflecting_anchor h.1 h.2.1
  have g := h.edges
  have v : Agree (Walk K e f o) (Dual (KernelEdges K) e true) :=
    fun x y z => (walk_scan h.1 a x y z).trans (scan_dual p x y z)
  have c : Abelian (KernelEdges (Walk K e f o)) e f := paired_comm (spine_under g p) (anchor_under g a) h.2.2
    (fun x y z => (v x y z).trans (g.dual e true x y z))
  exact fixed_datum.mpr (regenerate p a ((central_iff p).mp
    (central_under g.reverse ((central_iff (spine_under g p)).mpr c))) v
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1

theorem stable_iff (d : Frame K e f o) :
    Stable K e f o ↔ Equivalent (KernelEdges K) (KernelEdges (Walk K e f o)) ∧
      Fixed (Walk K e f o) e f o :=
  ⟨fun h => ⟨h.edges,h.fixed⟩,fun ⟨g,v⟩ => ⟨d,(reflects_iff d).mpr g,v.1.reach⟩⟩

theorem stable_actions (d : Frame K e f o) :
    Stable K e f o ↔ Reflects K e f o ∧ Survives K (Walk K e f o) o := by
  refine ⟨fun h => ⟨h.2.1,fun _ _ => lift_action (fixed_datum.mp h.fixed) h.edges.reverse⟩,?_⟩
  rintro ⟨r,j⟩
  have g := (reflects_iff d).mp r
  refine ⟨d,r,?_⟩
  intro a ra na
  obtain ⟨_,_,k,m,b⟩ := d.reach a ((g.radial e a).mpr ra) (fun v => na ((g.origin a).mp v))
  exact ⟨_,_,j _ _ k,m,b⟩

#print axioms Reflects
#print axioms Stable
#print axioms scan_walk
#print axioms reflecting_anchor
#print axioms reflects_iff
#print axioms Stable.edges
#print axioms Stable.fixed
#print axioms stable_iff
#print axioms stable_actions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
