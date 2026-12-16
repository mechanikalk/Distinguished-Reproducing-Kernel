import NativeGenerationShiftUnique

/-! Recover four probes from a plane. The two grid probes form one
crossing. The other records the sum and the sum with one more copy of
the height, so both readings can be prescribed by two subtractions. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Grid Pairing Plus Times Conjugate)
open PencilMoves (gram_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i o a b c d x y z k l u v w r t : X}

variable (p : ReciprocalPanel Q e f i)
include p

private theorem inclined (g : Grid Q e f e r k) (ct : Conjugate Q e f r t)
    (nt : ¬ Origin Q t) : Separates Q e k ∧ Separates Q f k := by
  obtain ⟨_,m,h,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := p.incidence.origin
  have test {x a b c d : X} (gx : Grid Q e f a b x) (b' : Times Q e f b t c)
      (out : Plus Q e f a c d) : Pairing Q e f x k d :=
    ⟨_,_,_,_,_,_,_,_,gx,g,m.conj_unit h,ct,m.times_one h gx.1,b',out⟩
  have match_rows {x y : X} (sk : Same Q k x y) (axis : Same Q e x y ∨ Same Q f x y) :
      SameRow Q x y := by
    obtain ⟨_,_,gx⟩ := p.incidence.cover x
    obtain ⟨_,_,gy⟩ := p.incidence.cover y
    obtain ⟨_,tx⟩ := m.product_exists h pr gx.2.1 ct.2.1
    obtain ⟨_,ty⟩ := m.product_exists h pr gy.2.1 ct.2.1
    obtain ⟨_,ax⟩ := m.sum_exists ho gx.1 (product_axis tx)
    obtain ⟨_,ay⟩ := m.sum_exists ho gy.1 (product_axis ty)
    obtain rfl := p.probe_rows_equal sk (test gx tx ax) (test gy ty ay)
    rcases axis with se | sf
    · obtain rfl := p.incidence.first gx gy se
      obtain rfl := m.cancel ho ax ay
      obtain rfl := m.right_cancel h pr p.no_box nt tx ty
      exact (p.incidence.labels gx gy).1
    · obtain rfl := p.incidence.second p.movements gx gy sf
      obtain rfl := (m.full_rays h pr).single tx ty
      obtain rfl := m.cancel ho (m.commute ho ax) (m.commute ho ay)
      exact (p.incidence.labels gx gy).1
  exact ⟨fun a b => match_rows b (.inl a),fun a b => match_rows b (.inr a)⟩

private theorem diagonal_crossing (g : Grid Q e f e e k) (l' : Grid Q e f e r l)
    (ct : Conjugate Q e f r t) (two : Plus Q e f e e t) : Crossing Q k l := by
  obtain ⟨_,m,h,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := p.incidence.origin
  intro x y
  obtain ⟨u,px⟩ := m.pairing_exists h pr x k
  obtain ⟨v,py⟩ := m.pairing_exists h pr y l
  obtain ⟨b,ub⟩ := m.solve ho (gram_axis px) (gram_axis py)
  have rb := ((m.vertical ho).mpr ub).axes.2.1
  obtain ⟨a,ba⟩ := m.solve ho rb (gram_axis px)
  have ra := ((m.vertical ho).mpr ba).axes.2.1
  obtain ⟨z,gz⟩ := m.make a b ra rb
  have ab := m.commute ho ba
  have one := m.conj_unit h
  have pz : Pairing Q e f z k u := ⟨_,_,_,_,_,_,_,_,gz,g,one,one,
    m.times_one h ra,m.times_one h rb,ab⟩
  obtain ⟨_,bt⟩ := m.product_exists h pr rb two.1
  have bb := m.left_dist h pr p.no_box two (m.times_one h rb) (m.times_one h rb) bt
  have qz : Pairing Q e f z l v := ⟨_,_,_,_,_,_,_,_,gz,l',one,ct,
    m.times_one h ra,bt,m.regroup h pr p.no_box ab bb ub⟩
  exact ⟨z,p.same_of_probe_rows (column_nonzero p g.2.2.1) px pz,
    p.same_of_probe_rows (column_nonzero p l'.2.2.1) qz py⟩

theorem four_of_panel (ne : ¬ Q e e) : Four Q := by
  obtain ⟨_,m,h,_⟩ := p.toPanel
  obtain ⟨_,ho⟩ := p.incidence.origin
  obtain ⟨_,two⟩ := m.sum_exists ho (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have nt := fun hz => ne ((p.toPanel.edge (m.unit_pairing h)).mpr ⟨_,hz,two⟩)
  obtain ⟨_,ct⟩ := m.conjugate_exists h two.1
  obtain ⟨k,gk⟩ := m.make e e (.inl rfl) (.inl rfl)
  obtain ⟨l,gl⟩ := m.make e _ (.inl rfl) ct.2.1
  have ct' := m.conj_involutive h p.projection p.no_box ct
  have sk := inclined p gk (m.conj_unit h) p.incidence.unit
  have sl := inclined p gl ct' nt
  refine ⟨e,f,k,l,p.incidence.unit,p.incidence.upright,column_nonzero p gk.2.2.1,
    column_nonzero p gl.2.2.1,?_,diagonal_crossing p gk gl ct' two,sk.1,sl.1,sk.2,sl.2⟩
  intro x y
  obtain ⟨_,_,gx⟩ := p.incidence.cover x
  obtain ⟨_,_,gy⟩ := p.incidence.cover y
  obtain ⟨z,gz⟩ := m.make _ _ gx.1 gy.2.1
  exact ⟨z,link (flip gx.2.2.1) gz.2.2.1,p.incidence.height gz gy⟩

omit p in
theorem four_of_plane (d : PlaneData Q e f) : Four Q := by
  obtain ⟨_,m⟩ := Direction.plane_iff.mp d
  have panel := m.panel
  have cen := (Direction.transitive_iff panel).mp m.directions
  exact four_of_panel panel (Basis.no_loops panel ((Basis.centered_iff panel).mp cen).1 e)

omit p in
theorem plane_slides_iff : PlaneData Q e f ↔
    Seed.Incidence Q e f ∧ Slides Q ∧ Four Q ∧
      (∀ a, Radial Q e a → ∃ D, Dilation Q D ∧ D e a) ∧
      Direction.MirrorAt Q e f ∧ Direction.Homogeneous Q e := by
  refine ⟨fun d => ⟨d.tests,slides_of_motion d.motion d.tests,four_of_plane d,
    d.motion.dilations,d.mirror,d.directions⟩,?_⟩
  exact fun ⟨g,s,c,d,r,t⟩ => ⟨g,movements g s c d,r,t⟩

#print axioms four_of_panel
#print axioms four_of_plane
#print axioms plane_slides_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
