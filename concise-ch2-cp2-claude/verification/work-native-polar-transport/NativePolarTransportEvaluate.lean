import NativePolarTransportBase

/-! A dilation carries a comparison at the unit column to every row.
The vertical reading of a point on the column ray gives the adjoint
incidence rule, even when either scaling factor is the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Times Conjugate Same)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x z b c d t : X}

theorem adjoint_evaluate (p : Spine Q e f o) (h : Adjoint Q e f x z)
    (m : Times Q e f b z t) (u : Times Q e f c x d) : Q b d ↔ Q t c := by
  obtain ⟨rz,k,gk,s⟩ := h
  obtain ⟨l,j,gl,gj,r⟩ := u
  have frame : ShiftFrame Q e f := ⟨p.frame,p.moves.shifts⟩
  have nk := frame.column_nonzero gk.2.2.1
  have nj := frame.column_nonzero gj.2.2.1
  have sj := (p.aligned_probe nk nj ⟨k,.inl rfl,p.labels gk gj⟩ z f).mp s
  obtain ⟨D,a,ab⟩ := p.moves.dilations b (product_axes m).1
  obtain ⟨v,av⟩ := a.total f
  obtain ⟨_,at'⟩ := a.total z
  have atz : D z t := p.incidence.rays.single (p.incidence.product p.moves a ab rz at') m ▸ at'
  have hit := a.compatible nj sj atz av l r
  have vert := p.incidence.test p.moves p.origin gl (p.incidence.image p.origin a ab av)
  have rt := product_axis m
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  exact symm.trans (vert.symm.trans (symm.trans (hit.symm.trans
    (symm.trans ((gl.2.2.1 _ rt).symm.trans symm)))))

theorem adjoint_column (p : Spine Q e f o) (h : Adjoint Q e f x z)
    (m : Times Q e f b z t) (u : Times Q e f c x d) (_nc : ¬ Origin Q c) :
    Q b d ↔ Q t c :=
  adjoint_evaluate p h m u

theorem adjoint_conjugate (p : Spine Q e f o) (a : Anchor Q e) (h : Adjoint Q e f x z) :
    Conjugate Q e f x z := by
  obtain ⟨_,g,_⟩ := h.2
  have rx := g.2.1
  refine ⟨rx,h.1,?_⟩
  intro w rw
  constructor
  · intro hit
    obtain ⟨u,m⟩ := p.product rw h.1
    exact ⟨u,m,(anchor_edge p.incidence p.moves a (product_axis m)).mp
      (p.symmetric ((adjoint_column p h m (p.unit_left rx) p.unit).mp hit))⟩
  · rintro ⟨u,m,neg⟩
    exact (adjoint_column p h m (p.unit_left rx) p.unit).mpr
      (p.symmetric ((anchor_edge p.incidence p.moves a (product_axis m)).mpr neg))

#print axioms adjoint_evaluate
#print axioms adjoint_column
#print axioms adjoint_conjugate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
