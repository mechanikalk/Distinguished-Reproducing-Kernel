import NativeSeedFixed

/-! Direct denominator and diagonal tests before completion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r t u v l m q : X}

variable {s : Bool}

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem spread_unit (g : Metric Q e f s x y q t) : Origin Q q ↔ t=e := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,diff⟩ := g
  constructor
  · intro ho
    exact p.single ho (p.plus_zero (PencilMoves.product_axis m) ho) diff
  · rintro rfl
    obtain ⟨_,ho⟩ := r.origin
    exact p.cancel ho (p.plus_zero (.inl rfl) ho) diff ▸ ho

theorem gram_equal (d : Denominator Q e f s x y z) (a : SignedForm Q e f s x y u)
    (c : Conjugate Q e f u v) (m : Times Q e f u v w) (g : Quadrance Q e f s x y q) :
    Origin Q q ↔ w=z := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,g⟩ := g
  apply (h.spread_unit g).trans
  obtain ⟨_,d',_,inv,_,a',_,c',_,m',k,_⟩ := g
  obtain rfl := p.denominator_unique r pr d d'
  obtain rfl := p.form_unique r pr a a'
  obtain rfl := r.functional p.grid r.origin p.make c c'
  obtain rfl := (p.full_rays r pr).single m m'
  constructor
  · rintro rfl
    exact p.right_cancel r pr h.no_box
      (p.factors_nonzero r pr inv (p.unit_from_reflection r)).2 k inv
  · rintro rfl
    exact (p.full_rays r pr).single k inv

theorem zero_diagonal (hq : Quadrance Q e f s x x q) : Origin Q q := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,a⟩ := p.signed_exists r pr s x x
  have c := h.fixed_form a
  obtain ⟨_,m⟩ := p.product_exists r pr c.1 c.1
  exact (h.gram_equal ⟨_,a,_,a,m⟩ a c m hq).mpr rfl

theorem compact_zero_iff (hz : SignedForm Q e f true x x z) : Origin Q z ↔ Q x x := by
  obtain ⟨_,p,r,s⟩ := h.toPanel
  obtain ⟨_,hp⟩ := p.pairing_exists r s x x
  have test := (p.zero_compact_form r s hp).trans (h.toPanel.edge hp).symm
  refine ⟨fun ho => test.mp ⟨z,hz,ho⟩,fun hit => ?_⟩
  obtain ⟨_,hw,ho⟩ := test.mpr hit
  exact p.form_unique r s hw hz ▸ ho

theorem compact_domain (x y : X) :
    MetricDomain Q e f true x y ↔ ¬ Q x x ∧ ¬ Q y y := by
  obtain ⟨_,p,r,s⟩ := h.toPanel
  constructor
  · rintro ⟨_,⟨_,ha,_,hb,prod⟩,hn⟩
    obtain ⟨nx,ny⟩ := p.factors_nonzero r s prod hn
    exact ⟨fun hit => nx ((h.compact_zero_iff ha).mpr hit),
      fun hit => ny ((h.compact_zero_iff hb).mpr hit)⟩
  · rintro ⟨nx,ny⟩
    obtain ⟨d,a,ha,b,hb,prod⟩ := p.denominator_exists r s true x y
    exact ⟨d,⟨a,ha,b,hb,prod⟩,(p.product_nonzero r s prod).mpr
      ⟨fun ho => nx ((h.compact_zero_iff ha).mp ho),
        fun ho => ny ((h.compact_zero_iff hb).mp ho)⟩⟩


theorem diagonal_labels (g : Projective.metric Q e s x x q t) : Origin Q q ∧ t=e := by
  have d := (h.metric_iff _ _ _ _ _).mp g
  have zero := h.zero_diagonal (s:=s) (x:=x) (q:=q) ⟨_,d⟩
  exact ⟨zero,(h.spread_unit d).mp zero⟩

theorem defined (x y : X) :
    (∃ q t, Projective.metric Q e true x y q t) ↔ ¬ Q x x ∧ ¬ Q y y :=
  (h.measurements.exists_iff true x y).symm.trans
    ((h.domain_iff true x y).trans (h.compact_domain x y))

theorem measured_incidence (pair : Projective.metric Q e true x y q t)
    (diag : Projective.metric Q e true x x a b) :
    (Q x y ↔ t=a) ∧ (Q x y ↔ q=b) := by
  obtain ⟨ha,rfl⟩ := h.diagonal_labels diag
  have inc := h.measurements.incident x y t ⟨q,pair⟩
  have eq : Q x y ↔ t=a := ⟨fun hit => h.moves.zero_unique (inc.mpr hit) ha,
    fun same => inc.mp (same.symm ▸ ha)⟩
  obtain ⟨cq,_,add⟩ := h.normalized ((h.metric_iff _ _ _ _ _).mp pair)
  refine ⟨eq,?_,?_⟩
  · intro hit
    exact h.moves.single ha (h.moves.plus_zero cq.1 (inc.mpr hit)) add
  · intro same
    subst q
    exact eq.mpr (h.moves.cancel ha add (h.moves.plus_zero (.inl rfl) ha))

#print axioms defined
#print axioms diagonal_labels
#print axioms measured_incidence
end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
