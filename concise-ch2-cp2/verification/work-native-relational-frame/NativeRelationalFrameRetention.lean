import NativeRelationalFrameContact

/-! One-way survival only on the marked column forces commutativity. Exact survival on every pair follows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

theorem retain_comm (d : Frame K e f o) (v : Overlap K e f o)
    (s : Retains K e f o) : Abelian (KernelEdges K) e f := by
  have p := d.spine
  have anc := shared_anchor d v
  have val := overlap_agrees d v
  have r := d.reach
  apply of_central_cubes p anc
  intro h i c a z hh ih ca
  have ra := (product_axes ca).2
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    obtain rfl := p.incidence.rays.single ca (p.times_zero_right (product_axis ih))
    exact p.times_zero_left (product_axis ih)
  obtain ⟨_,_,act,ma,_⟩ := r a ra na
  obtain ⟨b,nb⟩ := act.cols.total e
  obtain ⟨_,adj⟩ := adjoint_exists p (p.parallel_axis act.cols act.right (.inl rfl) nb)
  have ak := act.inverse p anc ma nb adj
  have m := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have one : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨y,ey⟩ := m.solve p.origin one (product_axes hh).1
  have ry := ((add _ _ _).mpr ey).2.1
  obtain ⟨u,my⟩ := act.rows.total y
  obtain ⟨_,ay⟩ := p.product ra ry
  obtain ⟨_,tk⟩ := p.product (product_axis ay) adj.1
  have shifted := pair_move p act.rows act.cols act.left act.right ma nb adj my nb
    (p.unit_pair ry) ay tk
  have entry : Walk K e f o y e c := (val _ _ _).mpr
    ⟨h,⟨_,p.unit_pair ry,(add _ _ _).mpr ey⟩,i,(mul _ _ _).mpr hh,(mul _ _ _).mpr ih⟩
  obtain ⟨_,⟨_,pair,plus⟩,_,sq,cu⟩ :=
    (val u b c).mp (s _ _ act _ _ _ _ ry my nb entry)
  obtain rfl := pair_unique p pair shifted
  have ex := (add _ _ _).mp plus
  obtain ⟨_,ia⟩ := p.product ex.1 ra
  have ah := conjugate_sum p ak ay tk ex ey ia
  exact commute_cube p ia ah ((mul _ _ _).mp sq) ((mul _ _ _).mp cu) hh ih ca

theorem retained_stable (d : Frame K e f o) (v : Overlap K e f o)
    (s : Retains K e f o) : Stable K e f o := by
  have a := shared_anchor d v
  have f := regenerate d.spine a (retain_comm d v s) (overlap_agrees d v)
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)
  exact (stable_iff d).mpr ⟨(reflects_iff d).mp ((overlap_reflects d).mp v),fixed_datum.mpr f.1⟩

theorem retained_iff (d : Frame K e f o) :
    Stable K e f o ↔ Overlap K e f o ∧ Retains K e f o := by
  refine ⟨fun h => ⟨(overlap_reflects d).mpr h.2.1,?_⟩,fun ⟨v,s⟩ => retained_stable d v s⟩
  exact fun _ _ m _ _ _ z _ x y => (((stable_actions d).mp h).2 _ _ m).labels x y z |>.mp

theorem retained_all (d : Frame K e f o) (v : Overlap K e f o) :
    Retains K e f o ↔ Survives K (Walk K e f o) o :=
  ⟨fun s => ((stable_actions d).mp (retained_stable d v s)).2,
    fun h _ _ m _ _ _ z _ x y => ((h _ _ m).labels x y z).mp⟩

#print axioms retain_comm
#print axioms retained_stable
#print axioms retained_iff
#print axioms retained_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
