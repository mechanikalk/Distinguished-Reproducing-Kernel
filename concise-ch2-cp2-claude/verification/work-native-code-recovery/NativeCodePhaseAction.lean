import NativeCodePhaseScale

/-! Every symmetry preserving the exact pairing values transports
the phase rule. For the imaginary mark this rule itself is a pairing
symmetry. Its inverse is the phase with conjugate scalar. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Opposite Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v a b c d o : X}

variable {j : X} {S : X → X → Prop}

theorem phase_image (g : PairAction Q e f S) (sx : S x u) (sy : S y v)
    (turn : PhaseTurn Q e f i x y) : PhaseTurn Q e f i u v := by
  intro z a b left right
  obtain ⟨w,sw⟩ := g.onto z
  exact turn w a b ((g.pairing sx sw a).mpr left) ((g.pairing sy sw b).mpr right)

theorem phase_invariant (Q : X → X → Prop) (e f i : X) :
    PairInvariant Q e f (PhaseTurn Q e f i) :=
  fun _ g _ _ _ _ sx sy => ⟨phase_image g sx sy,phase_image g.inverse sx sy⟩

variable (h : Three Q e f i)
include h

theorem phase_respects (sx : SameRow Q x u) (sy : SameRow Q y v)
    (turn : PhaseTurn Q e f i x y) : PhaseTurn Q e f i u v := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨ir,_,_,_,_,gx,m,n,gy⟩ := (phase_iff_scale h).mp turn
  obtain ⟨_,_,gu⟩ := p.grid.cover u
  obtain ⟨_,_,gv⟩ := p.grid.cover v
  obtain ⟨rfl,rfl⟩ := (p.row_labels r t h.no_box gx gu).mp sx
  obtain ⟨rfl,rfl⟩ := (p.row_labels r t h.no_box gy gv).mp sy
  exact (phase_iff_scale h).mpr ⟨ir,_,_,_,_,gu,m,n,gv⟩

theorem phase_reverse (inv : Inverse Q e f i j) :
    PhaseTurn Q e f j x y ↔ PhaseTurn Q e f i y x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  have ir := term_axis h (t:=.imag) rfl
  have jr : Radial Q e j := by obtain ⟨_,_,_,g,_⟩ := inv; exact g.2.1
  constructor
  · intro turn z a b left right
    obtain ⟨_,prod⟩ := p.product_exists r t ir (PencilMoves.gram_axis left)
    exact (p.undo r t h.no_box inv (turn z b a right left) prod).symm ▸ prod
  · intro turn z a b left right
    obtain ⟨_,prod⟩ := p.product_exists r t jr (PencilMoves.gram_axis left)
    exact (p.undo r t h.no_box (h.drawing_comm inv) (turn z b a right left) prod).symm ▸ prod

theorem phase_onto (y : X) : ∃ x, PhaseTurn Q e f i x y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,cj,_,inv⟩ := h.imag_unit
  obtain ⟨_,s⟩ := p.gram_multiple r t cj.2.1 y
  exact ⟨_,(phase_reverse h inv).mp ((phase_scale h cj.2.1).mpr s)⟩

theorem phase_second (cj : Conjugate Q e f i j) (ty : PhaseTurn Q e f i y v)
    (left : Pairing Q e f x y a) (right : Pairing Q e f x v b) :
    Times Q e f j a b := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ca⟩ := p.conjugate_exists r (PencilMoves.gram_axis left)
  obtain ⟨_,cb⟩ := p.conjugate_exists r (PencilMoves.gram_axis right)
  have prod := ty x _ _ (h.hermitian left ca) (h.hermitian right cb)
  exact (p.conj_times r cj (p.conj_involutive r t h.no_box ca)
    (p.conj_involutive r t h.no_box cb)).mp prod

theorem phase_pairing (tx : PhaseTurn Q e f i x u) (ty : PhaseTurn Q e f i y v)
    (z : X) : Pairing Q e f x y z ↔ Pairing Q e f u v z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,cj,_,inv⟩ := h.imag_unit
  obtain ⟨_,mid⟩ := p.pairing_exists r t x v
  obtain ⟨_,right⟩ := p.pairing_exists r t u v
  refine pairing_transport h (fun left => ?_) z
  exact (p.undo r t h.no_box inv (phase_second h cj ty left mid) (tx v _ _ mid right)).symm ▸ right

theorem phase_action : PairAction Q e f (PhaseTurn Q e f i) :=
  ⟨phase_exists h,phase_onto h,phase_respects h,phase_pairing h⟩

theorem phase_mirror (mx : Mirror Q e f x u) (my : Mirror Q e f y v) :
    PhaseTurn Q e f i x y ↔ PhaseTurn Q e f i u v :=
  phase_invariant Q e f i _ (mirror_action h) mx my

#print axioms phase_image
#print axioms phase_invariant
#print axioms phase_respects
#print axioms phase_reverse
#print axioms phase_onto
#print axioms phase_second
#print axioms phase_pairing
#print axioms phase_action
#print axioms phase_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile
