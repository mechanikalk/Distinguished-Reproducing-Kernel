import NativePolarTransportBase

/-! Two axial contacts determine a common probe reading. Dilating both contacts converts an arbitrary vertical contribution into a horizontal one. The products keep the conjugated inputs on the right. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable (p : Spine Q e f o)
include p

theorem form_axial (cc : Conjugate Q e f c r) (m : Times Q e f x r l) :
    Q x c ↔ Opposite Q e f e l := by
  apply (cc.2.2 x (product_axes m).1).trans
  exact ⟨fun ⟨_,t,neg⟩ => p.incidence.rays.single t m ▸ neg,fun neg => ⟨_,m,neg⟩⟩

theorem form_zero (a : Anchor Q e) (cc : Conjugate Q e f c r) (hr : Origin Q r) :
    c=o := by
  obtain rfl := p.pin hr
  apply p.silent cc.1
  intro x rx
  refine ⟨fun h => (p.origin x h).elim,fun hit => ?_⟩
  have bad := (form_axial p cc (p.times_zero_right rx)).mp (p.symmetric hit)
  exact (p.origin e (p.symmetric ((anchor_edge p.incidence p.moves a
    (zero_axis p.origin)).mpr bad))).elim

theorem form_hit (h : Grid Q e f c d v) (rx : Radial Q e x) : Q x c ↔ Q x v :=
  ⟨fun q => p.symmetric ((h.2.2.1 _ rx).mp (p.symmetric q)),
   fun q => p.symmetric ((h.2.2.1 _ rx).mpr (p.symmetric q))⟩

theorem form_same (xv : Q x v) (yv : Q y v) : Same Q v x y := by
  intro z rz
  exact ⟨fun h => (rz.resolve_right fun n => n ⟨x,p.symmetric xv,p.symmetric h⟩) ▸ yv,
         fun h => (rz.resolve_right fun n => n ⟨y,p.symmetric yv,p.symmetric h⟩) ▸ xv⟩

theorem form_transfer (a : Anchor Q e) (h : Grid Q e f c d v)
    (cc : Conjugate Q e f c r) (dd : Conjugate Q e f d s)
    (nr : ¬ Origin Q r) (ns : ¬ Origin Q s) (n : Times Q e f y s t) :
    ∃ z b, Times Q e f z r t ∧ Grid Q e f o y b ∧ Same Q v z b ∧ ¬ Origin Q v := by
  obtain ⟨_,j,_,rj,_,hit⟩ := id a
  have nj : ¬ Origin Q j := fun g => g _ hit
  have neg := (anchor_edge p.incidence p.moves a rj).mp (p.symmetric hit)
  obtain ⟨l,rl,lr,_⟩ := p.divide_right cc.2.1 nr rj
  obtain ⟨k,rk,ks,_⟩ := p.divide_right dd.2.1 ns rj
  obtain ⟨w,gw,_⟩ := p.incidence.stands p.moves p.origin rk
  have lv := (form_hit p h rl).mp ((form_axial p cc lr).mpr neg)
  have wv := p.symmetric ((p.incidence.test p.moves p.origin h gw).mpr
    (p.symmetric ((form_axial p dd ks).mpr neg)))
  have nv : ¬ Origin Q v := fun g => g _ (p.symmetric lv)
  obtain ⟨u,ru,uj,_⟩ := p.divide_right rj nj (product_axis n)
  obtain ⟨_,m,me⟩ := p.moves.dilations u ru
  obtain ⟨z,mz⟩ := m.total l
  obtain ⟨b,mb⟩ := m.total w
  obtain ⟨_,_,gb⟩ := p.cover b
  have ul := p.incidence.product p.moves m me rl mz
  obtain ⟨uo,uk⟩ := p.incidence.products p.moves m me mb gw gb
  have eo := p.incidence.rays.single uo (p.times_zero_right ru)
  have ey := p.cancel_right ns (p.associate uk ks uj) n
  rw [eo,ey] at gb
  exact ⟨z,b,p.associate ul lr uj,gb,m.compatible nv (form_same p lv wv) mz mb,nv⟩

theorem form_combine (g : Grid Q e f x y u) (nv : ¬ Origin Q v) (gb : Grid Q e f o y b)
    (same : Same Q v z b) (add : Plus Q e f x z j) : Q u v ↔ Q j v := by
  have m := Seed.moves p.incidence p.moves
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr add).2.1
  have xo := m.plus_zero g.1 p.origin
  have oy := m.commute p.origin (m.plus_zero gb.2.1 p.origin)
  have oo := m.plus_zero (zero_axis p.origin) p.origin
  have left : AddPoint Q e f x b u := ⟨_,_,_,_,_,_,p.row_zero g.1,gb,xo,oy,g⟩
  have right : AddPoint Q e f x z j :=
    ⟨_,_,_,_,_,_,p.row_zero g.1,p.row_zero rz,add,oo,p.row_zero add.1⟩
  exact (p.incidence.point_sum p.moves).compatible nv ident (flip same) left right v (.inl rfl)

theorem incidence_form (a : Anchor Q e) (g : Grid Q e f x y u) (h : Grid Q e f c d v)
    (cc : Conjugate Q e f c r) (dd : Conjugate Q e f d s) (m : Times Q e f x r l)
    (n : Times Q e f y s t) (sum : Plus Q e f l t w) : Q u v ↔ Opposite Q e f e w := by
  have q := Seed.moves p.incidence p.moves
  rcases p.split cc.2.1 with hr|nr
  · obtain rfl := form_zero p a cc hr
    obtain rfl := p.pin hr
    obtain rfl := p.incidence.rays.single m (p.times_zero_right g.1)
    obtain rfl := p.incidence.single p.moves sum
      (q.commute p.origin (q.plus_zero (product_axis n) p.origin))
    exact (p.incidence.test p.moves p.origin g h).trans (form_axial p dd n)
  rcases p.split dd.2.1 with hs|ns
  · obtain rfl := form_zero p a dd hs
    obtain rfl := p.pin hs
    obtain rfl := p.incidence.rays.single n (p.times_zero_right g.2.1)
    obtain rfl := p.incidence.single p.moves sum (q.plus_zero (product_axis m) p.origin)
    obtain rfl := p.incidence.strip _ _ _ p.origin h
    exact (g.2.2.1 _ cc.1).symm.trans (form_axial p cc m)
  obtain ⟨z,b,zr,gb,same,nv⟩ := form_transfer p a h cc dd nr ns n
  obtain ⟨j,add⟩ := q.sum_exists p.origin g.1 (product_axes zr).1
  obtain ⟨_,jr⟩ := p.product add.1 cc.2.1
  obtain rfl := p.incidence.single p.moves (p.right_dist add m zr jr) sum
  exact (form_combine p g nv gb same add).trans
    ((form_hit p h add.1).symm.trans (form_axial p cc jr))

#print axioms form_axial
#print axioms form_zero
#print axioms form_hit
#print axioms form_same
#print axioms form_transfer
#print axioms form_combine
#print axioms incidence_form
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
