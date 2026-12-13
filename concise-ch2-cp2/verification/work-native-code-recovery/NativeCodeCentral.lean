import NativeCodePhaseScale

/-! A symmetry preserving the pairing, whose graph is invariant
under the pairing symmetries, is determined by the image of e.
Only the mirror and the coordinate turn are needed for this bound. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

variable {S T : X → X → Prop} {j m d r t : X}

def Central (Q : X → X → Prop) (e f : X) (S : X → X → Prop) :=
  PairAction Q e f S ∧ PairInvariant Q e f S

def Touch (Q : X → X → Prop) (e : X) (S : X → X → Prop) :=
  ∃ x y, S e x ∧ S x y ∧ Q y e

variable (h : Three Q e f i)
include h

theorem fixed_axis (mx : Mirror Q e f x y) (eq : SameRow Q x y) : Radial Q e x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨a,b,c,gx,⟨o,ho,add⟩,gy⟩ := mx
  obtain ⟨_,rfl⟩ := (p.row_labels r t h.no_box gx gy).mp eq
  obtain ⟨_,two⟩ := p.sum_exists ho (.inl rfl) (.inl rfl)
  have rb := gx.2.1
  obtain ⟨_,mul⟩ := p.product_exists r t rb two.1
  have eq' := p.single ho (p.left_dist r t h.no_box two (p.times_one r rb) (p.times_one r rb) mul) add
  have bz : Origin Q b := by
    have zo : Times Q e f _ o o := ⟨_,_,p.on_axis two.1 ho,p.on_axis (.inl rfl) ho,two.1⟩
    exact (cancel_factor (p.full_rays r t) (h.two_nonzero two) zo (eq' ▸ h.drawing_comm mul)) ▸ ho
  exact (p.grid.strip _ _ _ bz gx).symm ▸ gx.1

theorem Central.axis (g : Central Q e f S) (first : S e x) : Radial Q e x := by
  obtain ⟨_,mx⟩ := (mirror_action h).total x
  exact fixed_axis h mx (g.1.unique h first
    ((g.2 _ (mirror_action h) (mirror_axis h (.inl rfl)) mx).mp first))

theorem basis_unique (g : PairAction Q e f S) (l : PairAction Q e f T)
    (ge : S e u) (le : T e u) (gf : S f v) (lf : T f v)
    (sx : S x y) : T x y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨w,wy⟩ := l.onto y
  obtain ⟨a,b,gx⟩ := p.grid.cover x
  obtain ⟨c,d,gw⟩ := p.grid.cover w
  have ca := (l.pairing wy le a).mpr ((g.pairing sx ge a).mp (pair_first h gx))
  have db := (l.pairing wy lf b).mpr ((g.pairing sx gf b).mp (pair_second h gx))
  have same : SameRow Q w x := (p.row_labels r t h.no_box gw gx).mpr
    ⟨p.pairing_unique r t (pair_first h gw) ca,p.pairing_unique r t (pair_second h gw) db⟩
  exact l.respects same (fun _ => Iff.rfl) wy

theorem Central.equal (g : Central Q e f S) (l : Central Q e f T)
    (ge : S e u) (le : T e u) (x y : X) : S x y ↔ T x y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have turn : Turn Q e f f e :=
    ⟨_,_,_,p.mark_from_projection t (p.unit_from_reflection r) ho,
      ⟨_,ho,p.plus_zero (zero_axis ho) ho⟩,p.on_axis (.inl rfl) ho⟩
  obtain ⟨v,tv⟩ := (turn_action h).onto u
  have gf := (g.2 _ (turn_action h) turn tv).mpr ge
  have lf := (l.2 _ (turn_action h) turn tv).mpr le
  exact ⟨basis_unique h g.1 l.1 ge le gf lf,basis_unique h l.1 g.1 le ge lf gf⟩

/-- Incidence of the second image with the starting unit forces the
first image to square to the opposite unit. -/
theorem Central.root (g : Central Q e f S) (first : S e x) (second : S x y) (hit : Q y e) :
    ∃ m, Opposite Q e f e m ∧ Times Q e f x x m := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have rx := g.axis h first
  have one := p.on_axis (.inl rfl) ho
  have gx := p.on_axis rx ho
  have rot : PhaseTurn Q e f x e x := (phase_scale h rx).mpr
    ⟨rx,_,_,_,_,one,p.times_one r rx,⟨x,e,gx,one,rx⟩,gx⟩
  obtain ⟨m,ey⟩ := p.pairing_exists r t e y
  have neg := (h.edge_pairing ey).mp (p.grid.reverse _ _ (.inl rfl) hit)
  obtain ⟨w,ex⟩ := p.pairing_exists r t e x
  have xy := (g.1.pairing first second _).mp ex
  have xx := (g.1.pairing first first _).mp (p.unit_pairing r)
  have xw := rot _ _ _ ex xx
  obtain ⟨_,ha,opp⟩ := p.mul_neg_one r t neg (rot _ _ _ ey xy)
  obtain ⟨_,hb,em⟩ := id neg
  obtain ⟨j,x2⟩ := p.product_exists r t rx rx
  have zo : Times Q e f x o o := ⟨x,e,gx,one,rx⟩
  have sum := p.left_dist r t h.no_box (p.zero_unique ha ho ▸ opp) x2 xw zo
  have eq := p.cancel ho (p.commute ho sum) (p.zero_unique hb ho ▸ em)
  exact ⟨m,neg,eq ▸ x2⟩

theorem Central.mark (g : Central Q e f S) (first : S e x) (second : S x y) (hit : Q y e) :
    Three Q e f x := by
  obtain ⟨_,_,_,_,_,neg,roots,marks⟩ := h.orientations
  obtain ⟨_,⟨_,ho,op⟩,sq⟩ := g.root h first second hit
  obtain ⟨_,hz,t⟩ := neg
  have p := h.ground.2.moves
  have eq := p.cancel ho op (p.zero_unique hz ho ▸ t)
  exact (marks x).mpr ((roots x).mp (eq ▸ sq))

#print axioms Central.axis
#print axioms Central.equal
#print axioms Central.root
#print axioms Central.mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile
