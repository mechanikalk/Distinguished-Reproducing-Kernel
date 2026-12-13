import NativeNormDraw
import NativeNormParts
import NativeNormDifference

/-! A difference of two measured ratios characterizes the fixed scalars. Two such differences give unique scalar components relative to a recovered quarter turn. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

open PencilMoves (cancel_factor)

def DrawReal (L : X → X → X → Prop) (x : X) :=
  ∃ a b, DrawNorm L a ∧ DrawNorm L b ∧ DrawRead L DrawAdd a x b

def DrawParts (L : X → X → X → Prop) (i x a b : X) :=
  DrawReal L a ∧ DrawReal L b ∧ ∃ u, DrawRead L DrawMultiply i b u ∧ DrawRead L DrawAdd a u x

def DrawCoordinates (L : X → X → X → Prop) (i : X) :=
  ∀ x, DrawValues L x ↔ ∃ a b, DrawParts L i x a b ∧
    ∀ r s, DrawParts L i x r s → r=a ∧ s=b

theorem norm_draw_real (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (x : X) :
    DrawReal L x ↔ Adjoint Q e f x x := by
  have p := d.1.geometry.spine
  have add (a b : X) := ((matches_drawings d v).add a x b).trans
    ((measured_iff.mpr d).arithmetic.plus a x b)
  constructor
  · rintro ⟨_,_,ha,hb,s⟩
    exact norm_fixed_gap p (norm_square_fixed p ((norm_draw d v _).mp ha))
      (norm_square_fixed p ((norm_draw d v _).mp hb)) ((add _ _).mp s)
  intro h
  obtain ⟨_,_,sa,sb,s⟩ := norm_difference p h
  exact ⟨_,_,(norm_draw d v _).mpr sa,(norm_draw d v _).mpr sb,(add _ _).mpr s⟩

theorem norm_draw_parts (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (i x a b : X) :
    DrawParts L i x a b ↔ Adjoint Q e f a a ∧ Adjoint Q e f b b ∧
      ∃ u, Times Q e f i b u ∧ Plus Q e f a u x := by
  have k := matches_drawings d v
  have r := (measured_iff.mpr d).arithmetic
  exact and_congr (norm_draw_real d v a) (and_congr (norm_draw_real d v b)
    (exists_congr fun u => and_congr ((k.mul i b u).trans (r.times i b u))
      ((k.add a u x).trans (r.plus a u x))))

variable (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
variable (turn : Basis.Turning Q e f i)
include p anc m turn

theorem norm_real_double (ha : Adjoint Q e f a a) (hb : Adjoint Q e f b b)
    (mul : Times Q e f i b u) (add : Plus Q e f a u x) (hx : Adjoint Q e f x y)
    (sum : Plus Q e f x y z) : Plus Q e f a a z := by
  have j := m.panel.moves
  obtain ⟨_,bb⟩ := p.product hb.1 hb.1
  obtain ⟨_,skew,⟨_,ho,neg⟩,_⟩ := turn.imag_term (adjoint_conjugate p anc hb) mul bb
  have star := (j.conj_plus m.panel.reflection (adjoint_conjugate p anc ha) skew
    (adjoint_conjugate p anc hx)).mp add
  obtain ⟨_,twice⟩ := j.sum_exists ho ha.1 ha.1
  have eq := Direction.Interpolation.crossed m.panel add star twice neg sum
  exact j.single ho (j.plus_zero twice.1 ho) eq ▸ twice

theorem norm_parts_unique (ha : Adjoint Q e f a a) (hb : Adjoint Q e f b b)
    (iu : Times Q e f i b u) (au : Plus Q e f a u x)
    (hr : Adjoint Q e f r r) (ht : Adjoint Q e f t t)
    (iv : Times Q e f i t v) (rv : Plus Q e f r v x) : a=r ∧ b=t := by
  have j := m.panel.moves
  obtain ⟨_,hx⟩ := adjoint_exists p au.1
  obtain ⟨_,sum⟩ := j.sum_exists p.origin au.1 hx.1
  obtain ⟨_,two⟩ := j.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have twice {d : X} (rd : Radial Q e d) {z : X} (s : Plus Q e f d d z) :
      ∃ w, Plus Q e f e e w ∧ Times Q e f w d z := by
    obtain ⟨_,mul⟩ := p.product two.1 rd
    have op := p.unit_left rd
    exact ⟨_,two,j.single p.origin (p.right_dist two op op mul) s ▸ mul⟩
  obtain ⟨_,l,da⟩ := twice ha.1 (norm_real_double p anc m turn ha hb iu au hx sum)
  obtain ⟨_,k,dr⟩ := twice hr.1 (norm_real_double p anc m turn hr ht iv rv hx sum)
  obtain rfl := j.single p.origin l k
  obtain rfl := cancel_factor p.incidence.rays (exterior_live p (unit_square p) l) da dr
  obtain rfl := j.cancel p.origin au rv
  obtain ⟨_,_,_,ij⟩ := turn.imag_unit
  exact ⟨rfl,cancel_factor p.incidence.rays (live_factors p
    ((m.panel.times_iff _ _ _).mpr ij) p.unit).1 iu iv⟩

omit p anc in
theorem norm_coordinates (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    DrawCoordinates L i := by
  have h := d.1.geometry
  intro x
  apply (draw_axis d v _).trans
  constructor
  · intro rx
    obtain ⟨_,_,_,ha,hb,mul,add⟩ := norm_parts h.spine h.anchor m turn rx
    refine ⟨_,_,(norm_draw_parts d v _ _ _ _).mpr ⟨ha,hb,_,mul,add⟩,?_⟩
    intro r s g
    obtain ⟨hr,hs,_,prod,sum⟩ := (norm_draw_parts d v _ _ _ _).mp g
    exact norm_parts_unique h.spine h.anchor m turn hr hs prod sum ha hb mul add
  rintro ⟨_,_,g,_⟩
  obtain ⟨_,_,_,_,sum⟩ := (norm_draw_parts d v _ _ _ _).mp g
  exact sum.1

#print axioms DrawReal
#print axioms DrawParts
#print axioms DrawCoordinates
#print axioms norm_draw_real
#print axioms norm_draw_parts
#print axioms norm_real_double
#print axioms norm_parts_unique
#print axioms norm_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
