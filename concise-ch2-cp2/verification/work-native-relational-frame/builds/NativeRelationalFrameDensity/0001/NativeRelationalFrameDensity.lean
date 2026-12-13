import NativeRelationalFrameDecision
import NativeRelationalFrameTranspose

/-! It suffices to rule out the absence of a motion for each nonzero scalar. Only equality on the axis has to be decided. -/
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

def DetectsZero (K : X → X → X → Prop) (e o : X) :=
  ∀ x, Radial (KernelEdges K) e x →
    (∀ t, Seen K e o t → ¬ KernelEdges K x t) → Origin (KernelEdges K) x

def Dense (K : X → X → X → Prop) (e o : X) :=
  ∀ a, Radial (KernelEdges K) e a → ¬ Origin (KernelEdges K) a → ¬ ¬ Seen K e o a

theorem detects_zero (p : Spine (KernelEdges K) e f o) (r : Recognizes K e o) :
    DetectsZero K e o := by
  intro x rx miss
  exact (p.split rx).resolve_right fun nx =>
    weak_seen p r rx nx (fun ⟨_,v,k⟩ => miss _ v k)

theorem dense_comm (p : Spine (KernelEdges K) e f o) (anc : Anchor (KernelEdges K) e)
    (r : Dense K e o) (val : Agree K (Dual (KernelEdges K) e true)) :
    Abelian (KernelEdges K) e f := by
  apply of_central_cubes p anc
  intro h i c a z hh ih ca
  have ra := (product_axes ca).2
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    obtain rfl := p.incidence.rays.single ca (p.times_zero_right (product_axis ih))
    exact p.times_zero_left (product_axis ih)
  obtain ⟨u',back⟩ := p.product ra (product_axis ih)
  rcases axis_decision p (product_axis ca) (product_axis back) with eq|ne
  · exact eq.symm ▸ back
  exfalso
  apply r a ra na
  rintro ⟨_,_,act,ma⟩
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
  have entry : K y e c := (val _ _ _).mpr
    ⟨h,⟨_,p.unit_pair ry,(add _ _ _).mpr ey⟩,i,(mul _ _ _).mpr hh,(mul _ _ _).mpr ih⟩
  obtain ⟨_,⟨_,pair,plus⟩,_,sq,cu⟩ :=
    (val u b c).mp ((act.labels my nb c).mp entry)
  obtain rfl := pair_unique p pair shifted
  have ex := (add _ _ _).mp plus
  obtain ⟨_,ia⟩ := p.product ex.1 ra
  have ah := conjugate_sum p ak ay tk ex ey ia
  apply ne
  apply p.incidence.rays.single _ back
  exact commute_cube p ia ah ((mul _ _ _).mp sq) ((mul _ _ _).mp cu) hh ih ca

#print axioms DetectsZero
#print axioms Dense
#print axioms detects_zero
#print axioms dense_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
