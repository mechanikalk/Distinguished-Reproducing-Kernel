import NativeProjectiveBalanceRules

/-! The stopping label given by the third doubling selects the third
iterate on every radial input. Only the forward implication needs the
anchor. The reverse constructs a track with two steps and one final move. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Generation
open NativeIncidencePlane (Radial Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o h i t x b j c z : X}

theorem Reached.track (r : Reached K e f o x z t) : Track K e f o x z t := by
  obtain ⟨_,_,g,s,u⟩ := r
  exact fun P init next => next _ _ _ _ (g P init next) s u

theorem reached_cube (d : Frame K e f o)
    (two : Plus (KernelEdges K) e f e e h)
    (sq : Times (KernelEdges K) e f h h i) (cu : Times (KernelEdges K) e f i h t)
    (ex : Plus (KernelEdges K) e f e x b)
    (bb : Times (KernelEdges K) e f b b j) (jb : Times (KernelEdges K) e f j b c) :
    Reached K e f o x c t := by
  have p := d.spine
  obtain ⟨_,bj⟩ := p.product ex.1 (product_axis bb)
  obtain ⟨_,hi⟩ := p.product two.1 (product_axis sq)
  have b₃ : Times (KernelEdges K) e f b j c := (p.mul_assoc bb bb jb bj).symm ▸ bj
  have h₃ : Times (KernelEdges K) e f h i t := (p.mul_assoc sq sq cu hi).symm ▸ hi
  refine ⟨j,i,?_,(step_iff d ex).mpr b₃,(step_iff d two).mpr h₃⟩
  intro P init next
  have first := next e e b h init ((step_iff d ex).mpr (p.unit_right ex.1))
    ((step_iff d two).mpr (p.unit_right two.1))
  exact next b h j i first ((step_iff d ex).mpr bb) ((step_iff d two).mpr sq)

theorem reached_three (d : Frame K e f o) (anc : Anchor (KernelEdges K) e)
    (two : Plus (KernelEdges K) e f e e h)
    (sq : Times (KernelEdges K) e f h h i) (cu : Times (KernelEdges K) e f i h t)
    (ex : Plus (KernelEdges K) e f e x b)
    (bb : Times (KernelEdges K) e f b b j) (jb : Times (KernelEdges K) e f j b c) :
    Reached K e f o x z t ↔ z=c := by
  refine ⟨fun r => ?_,fun eq => eq.symm ▸ reached_cube d two sq cu ex bb jb⟩
  have p := d.spine
  have rx := ((join_iff p).mpr ex).2.1
  obtain ⟨_,u,ux⟩ := p.moves.dilations x rx
  have path := (track_iff d u ux).mp r.track
  obtain ⟨_,_,a,g,h⟩ := (path_three p anc two sq cu).mp path
  exact (return_iff p u (identity_dilation _) ux rfl (p.unit_right rx) (p.unit_left rx)
    ex ex bb jb).mp ⟨_,_,a.elim id advance_identity.mpr,g.elim advance_identity.mp id,
    h.elim id advance_identity.mpr⟩

theorem datum_column (d : Datum K e f o) : Column K e f o := by
  have p := d.spine
  obtain ⟨_,_,resp,sample⟩ := free_iff.mpr (pencil_data_iff.mpr d)
  obtain ⟨_,_,t,two,sq,cu⟩ := diagonal_exists p
  have stop := ((sample_iff p two sq cu).mp sample t).mpr rfl
  intro a ra z k
  obtain ⟨_,ex⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) ra
  obtain ⟨_,bb⟩ := p.product ex.1 ex.1
  obtain ⟨_,jb⟩ := p.product (product_axis bb) ex.1
  exact ⟨t,stop,(reached_three (datum_frame d) d.anchor two sq cu ex bb jb).mpr
    ((path_unit p d.anchor resp sample ra ex bb jb).mp k)⟩

#print axioms Reached.track
#print axioms reached_cube
#print axioms reached_three
#print axioms datum_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
