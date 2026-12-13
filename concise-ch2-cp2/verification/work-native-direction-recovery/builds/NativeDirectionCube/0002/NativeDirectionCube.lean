import NativeDirectionIncidence

/-! Two distinct points with the same cube give (a+b)² = ab
and a vanishing sum of the three squares of a, b and a+b.
For fixed points of conjugation the first two squares form a
single scalar norm. This needs only definiteness on the ray. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Plus Times Conjugate)
open PencilMoves (product_axis zero_axis)
open Seed (Cube ReciprocalPanel norm_input)
variable {X : Type} {Q : X → X → Prop} {e f i a b s u v w d o z : X}
variable (p : ReciprocalPanel Q e f i)
include p

theorem cube_factor (x : Cube Q e a z) (y : Cube Q e b z)
    (ne : a≠b) (sum : Plus Q e f a b s) (ab : Times Q e f a b w) :
    Times Q e f s s w ∧ ∃ u v d o, Times Q e f a a u ∧ Times Q e f b b v ∧
      Plus Q e f u v d ∧ Plus Q e f d w o ∧ Origin Q o := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,a2,a3⟩ := x
  obtain ⟨_,b2,b3⟩ := y
  have aa := (p.times_iff _ _ _).mp a2
  have bb := (p.times_iff _ _ _).mp b2
  have ra := ((m.vertical ho).mpr sum).axes.1
  have rb := ((m.vertical ho).mpr sum).axes.2.1
  obtain ⟨_,sa⟩ := m.product_exists r t ra sum.1
  obtain ⟨_,sb⟩ := m.product_exists r t rb sum.1
  have sa' := m.left_dist r t hb sum aa ab sa
  have sb' := m.left_dist r t hb sum (p.drawing_comm ab) bb sb
  obtain ⟨D,d1⟩ := m.sum_exists ho (product_axis sa) (product_axis bb)
  have d2 := m.regroup r t hb sa' sb' d1
  have hz : Origin Q D := by
    intro v hit
    obtain ⟨_,asb⟩ := m.product_exists r t ra (product_axis sb)
    obtain ⟨_,bsa⟩ := m.product_exists r t rb (product_axis sa)
    obtain ⟨_,abs⟩ := m.product_exists r t (product_axis ab) sum.1
    have eq := (m.mul_assoc r t hb ab sb abs asb).symm.trans
      (m.mul_assoc r t hb (p.drawing_comm ab) sa abs bsa)
    obtain ⟨_,ad⟩ := m.product_exists r t ra d1.1
    obtain ⟨_,bd⟩ := m.product_exists r t rb d1.1
    have aD := m.left_dist r t hb d2 (p.drawing_comm ((p.times_iff _ _ _).mp a3)) asb ad
    have bD := m.left_dist r t hb d1 bsa (p.drawing_comm ((p.times_iff _ _ _).mp b3)) bd
    have same := m.single ho (m.commute ho aD) (eq.symm ▸ bD)
    exact ne (m.right_cancel r t hb (fun h => h v hit) (same ▸ ad) bd)
  have out := m.regroup r t hb d1 (m.commute ho sb')
    (m.commute ho (m.plus_zero (product_axis ab) hz))
  obtain ⟨_,ss⟩ := m.product_exists r t sum.1 sum.1
  have prod := m.left_dist r t hb sum (p.drawing_comm sa) (p.drawing_comm sb) ss
  obtain ⟨_,squares⟩ := m.sum_exists ho (product_axis aa) (product_axis bb)
  have gap := m.regroup r t hb (m.commute ho sa') squares d1
  exact ⟨m.single ho prod out ▸ ss,_,_,_,D,aa,bb,squares,m.commute ho gap,hz⟩

theorem cube_defect (x : Cube Q e a z) (y : Cube Q e b z)
    (ne : a≠b) (sum : Plus Q e f a b s) (ab : Times Q e f a b w) :
    Times Q e f s s w :=
  (cube_factor p x y ne sum ab).1

theorem cube_gap (x : Cube Q e a z) (y : Cube Q e b z)
    (ne : a≠b) (sum : Plus Q e f a b s) :
    ∃ u v w d o, Times Q e f a a u ∧ Times Q e f b b v ∧ Times Q e f s s w ∧
      Plus Q e f u v d ∧ Plus Q e f d w o ∧ Origin Q o := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have axes := ((m.vertical ho).mpr sum).axes
  obtain ⟨_,ab⟩ := m.product_exists r t axes.1 axes.2.1
  obtain ⟨ss,_,_,_,_,aa,bb,h,add,hz⟩ := cube_factor p x y ne sum ab
  exact ⟨_,_,_,_,_,aa,bb,ss,h,add,hz⟩

theorem ray_two_zero (clear : ∀ x, Radial Q e x → ¬ Q x x)
    (na : NormGraph Q e f a u) (nb : NormGraph Q e f b v)
    (sum : Plus Q e f u v o) (ho : Origin Q o) : Origin Q a ∧ Origin Q b := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨_,g⟩ := m.make a b (norm_input na) (norm_input nb)
  have ox := (m.diagonal_origin r t p.no_box p.drawing_comm clear
    (Basis.grid_pair p g na nb sum)).mp ho
  obtain ⟨ea,eb⟩ := m.point_labels r (m.on_axis (zero_axis ox) ox) g
  exact ⟨ea ▸ ox,eb ▸ ox⟩

theorem fixed_cube (clear : ∀ x, Radial Q e x → ¬ Q x x)
    (turn : Basis.Turning Q e f i) (ca : Conjugate Q e f a a)
    (cb : Conjugate Q e f b b) (x : Cube Q e a z) (y : Cube Q e b z) : a=b := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  rcases m.axis_split r ca.1 cb.1 with eq|ne
  · exact eq
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,sum⟩ := m.sum_exists ho ca.1 cb.1
  obtain ⟨_,_,_,_,_,aa,bb,ss,squares,add,hz⟩ := cube_gap p x y ne sum
  obtain ⟨_,cs⟩ := m.conjugate_exists r sum.1
  have star := m.single ho ((m.conj_plus r ca cb cs).mp sum) sum ▸ cs
  obtain ⟨_,ci,_⟩ := turn.imag_unit
  obtain ⟨_,ib⟩ := m.product_exists r t ci.1 cb.1
  obtain ⟨_,pair⟩ := m.sum_exists ho ca.1 (product_axis ib)
  have np := turn.imag_norm ca cb ib pair aa bb squares
  have op := (ray_two_zero p clear np ⟨_,star,ss⟩ add hz).1
  obtain ⟨_,cp,mp⟩ := np
  have od := (m.norm_zero r t cp (p.drawing_comm mp)).mpr op
  obtain ⟨oa,ob⟩ := ray_two_zero p clear ⟨_,ca,aa⟩ ⟨_,cb,bb⟩ squares od
  exact m.zero_unique oa ob

theorem fixed_cube_definite (d : TripleDefinite Q e f)
    (ca : Conjugate Q e f a a) (cb : Conjugate Q e f b b)
    (x : Cube Q e a z) (y : Cube Q e b z) : a=b := by
  obtain ⟨_,m,r,_⟩ := p.toPanel
  rcases m.axis_split r ca.1 cb.1 with eq|ne
  · exact eq
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,sum⟩ := m.sum_exists ho ca.1 cb.1
  obtain ⟨_,_,_,_,_,aa,bb,ss,squares,add,hz⟩ := cube_gap p x y ne sum
  obtain ⟨_,cs⟩ := m.conjugate_exists r sum.1
  have star := m.single ho ((m.conj_plus r ca cb cs).mp sum) sum ▸ cs
  obtain ⟨oa,ob,_⟩ := d _ _ _ _ _ _ _ _ ⟨_,ca,aa⟩ ⟨_,cb,bb⟩ ⟨_,star,ss⟩ squares add hz
  exact m.zero_unique oa ob

#print axioms fixed_cube_definite
#print axioms cube_factor
#print axioms cube_defect
#print axioms cube_gap
#print axioms ray_two_zero
#print axioms fixed_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
