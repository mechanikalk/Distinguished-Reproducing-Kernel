import NativeDirectionPhaseScale

/-! A central action commutes with the mirror, so its image of the
first unit lies on the scalar axis. Transport to the other basis
point then determines the entire action from that single image. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Opposite Conjugate Pairing)
open PencilMoves (zero_axis gram_axis product_axis cancel_factor)
open Seed (ReciprocalPanel)
variable {X : Type} {Q : X → X → Prop} {e f i j k x y z u v w a b c d o : X}
variable {S T : X → X → Prop}
variable (p : ReciprocalPanel Q e f i)
include p

theorem opposite_product (ox : Opposite Q e f x u) (oy : Opposite Q e f y v)
    (prod : Times Q e f x y z) : Times Q e f u v z := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨o,ho,add⟩ := ox
  obtain ⟨_,hj,other⟩ := oy
  have ax := ((m.vertical ho).mpr add).axes
  have ay := ((m.vertical hj).mpr other).axes
  obtain ⟨_,xv⟩ := m.product_exists r t ax.1 ay.2.1
  obtain ⟨_,uv⟩ := m.product_exists r t ax.2.1 ay.2.1
  have left := m.left_dist r t hb (m.zero_unique hj ho ▸ other) prod xv (p.mul_zero ax.1 ho)
  have right := m.left_dist r t hb add (p.drawing_comm xv) (p.drawing_comm uv) (p.mul_zero ay.2.1 ho)
  exact m.cancel ho right (m.commute ho left) ▸ uv

theorem mirror_action : PairAction Q e f (Mirror Q e f) := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have total (x : X) : ∃ y, Mirror Q e f x y := by
    obtain ⟨a,_,gx⟩ := m.grid.cover x
    obtain ⟨b,neg⟩ := m.solve ho gx.2.1 (zero_axis ho)
    obtain ⟨y,gy⟩ := m.make a b gx.1 ((m.vertical ho).mpr neg).axes.2.1
    exact ⟨y,_,_,_,gx,⟨o,ho,neg⟩,gy⟩
  refine ⟨total,fun y => (total y).imp (fun _ => m.mirror_back),?_,?_⟩
  · rintro _ _ u v sx sy ⟨_,_,_,gx,opp,gy⟩
    obtain ⟨_,_,gu⟩ := m.grid.cover u
    obtain ⟨_,_,gv⟩ := m.grid.cover v
    obtain ⟨rfl,rfl⟩ := (m.row_labels r t hb gx gu).mp sx
    obtain ⟨rfl,rfl⟩ := (m.row_labels r t hb gy gv).mp sy
    exact ⟨_,_,_,gu,opp,gv⟩
  · intro _ _ _ _ mx my z
    refine pairing_transport p (fun pair => ?_) z
    obtain ⟨_,_,_,_,_,_,_,_,gx,gy,ca,cb,ma,mb,sum⟩ := pair
    obtain ⟨_,ox,gu⟩ := m.mirror_grid r gx mx
    obtain ⟨_,oy,gv⟩ := m.mirror_grid r gy my
    obtain ⟨_,cc⟩ := m.conjugate_exists r gv.2.1
    have mc := opposite_product p ox ((m.conj_opposite r cb cc).mp oy) mb
    exact ⟨_,_,_,_,_,_,_,_,gu,gv,ca,cc,ma,mc,sum⟩

theorem mirror_axis (rx : Radial Q e x) : Mirror Q e f x x := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  have g := p.moves.on_axis rx ho
  exact ⟨_,_,_,g,⟨_,ho,p.moves.plus_zero (zero_axis ho) ho⟩,g⟩

theorem fixed_axis (ne : ¬ Q e e) (mx : Mirror Q e f x y) (eq : SameRow Q x y) :
    Radial Q e x := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,b,_,gx,⟨o,ho,add⟩,gy⟩ := mx
  obtain ⟨_,rfl⟩ := (m.row_labels r t hb gx gy).mp eq
  obtain ⟨_,two⟩ := m.sum_exists ho (.inl rfl) (.inl rfl)
  have nz := fun hz => ne ((p.toPanel.edge (m.unit_pairing r)).mpr ⟨_,hz,two⟩)
  obtain ⟨_,mul⟩ := m.product_exists r t gx.2.1 two.1
  have same := m.single ho (m.left_dist r t hb two (m.times_one r gx.2.1)
    (m.times_one r gx.2.1) mul) add
  have bz : Origin Q b :=
    cancel_factor (m.full_rays r t) nz (p.mul_zero two.1 ho) (same ▸ p.drawing_comm mul) ▸ ho
  exact (m.grid.strip _ _ _ bz gx).symm ▸ gx.1

theorem central_axis (ne : ¬ Q e e) (g : Central Q e f S) (first : S e j) : Radial Q e j := by
  obtain ⟨_,mirror⟩ := (mirror_action p).total j
  have moved := (g.2 _ (mirror_action p) (mirror_axis p (.inl rfl)) mirror).mp first
  exact fixed_axis p ne mirror ((bridge_of_pair p g.1).same_row first moved)

theorem basis_unique (g : PairAction Q e f S) (l : PairAction Q e f T)
    (ge : S e u) (le : T e u) (gf : S f v) (lf : T f v) (sx : S x y) : T x y := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨w,wy⟩ := l.onto y
  obtain ⟨a,b,gx⟩ := m.grid.cover x
  obtain ⟨_,_,gw⟩ := m.grid.cover w
  have ca := (l.pairing wy le a).mpr ((g.pairing sx ge a).mp (pair_first p gx))
  have db := (l.pairing wy lf b).mpr ((g.pairing sx gf b).mp (pair_second p gx))
  have same := (m.row_labels r t hb gw gx).mpr
    ⟨m.pairing_unique r t (pair_first p gw) ca,m.pairing_unique r t (pair_second p gw) db⟩
  exact l.respects same (fun _ => Iff.rfl) wy

theorem central_phase (clean : ∀ x, ¬ Q x x) (g : Central Q e f S) (first : S e j) :
    Radial Q e j ∧ ∀ x y, S x y ↔ PhaseTurn Q e f j x y := by
  have rj := central_axis p (clean e) g first
  have one := p.moves.unit_pairing p.reflection
  have action := phase_action p rj ((g.1.pairing first first e).mp one)
  have unit := phase_unit p rj
  obtain ⟨_,ho⟩ := p.reflection.origin
  have second := p.moves.mark_from_projection p.projection p.incidence.unit ho
  obtain ⟨_,rot,fe⟩ := align_rows p clean (pair_second p second) one
  obtain ⟨_,rj'⟩ := rot.onto j
  have gf := (g.2 _ rot fe rj').mpr first
  have lf := (phase_invariant Q e f j _ rot fe rj').mpr unit
  exact ⟨rj,fun _ _ => ⟨basis_unique p g.1 action first unit gf lf,
    basis_unique p action g.1 unit first lf gf⟩⟩

#print axioms opposite_product
#print axioms mirror_action
#print axioms mirror_axis
#print axioms fixed_axis
#print axioms central_axis
#print axioms basis_unique
#print axioms central_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
