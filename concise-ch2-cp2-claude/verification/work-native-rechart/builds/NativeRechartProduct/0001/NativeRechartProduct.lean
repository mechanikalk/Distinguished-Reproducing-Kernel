import NativeRechartLaw

/-! Successive shifts multiply the compact forms in order. Returning to the origin exchanges the two signs. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem chart_form_product (p : Spine Q e f o) (anc : Anchor Q e)
    (r : RowChart Q e f o x y u) (s : IntrinsicSum Q y v w)
    (l : Projective.form Q e true x y a) (k : Projective.form Q e true u v b)
    (g : Projective.form Q e true x w c) : Times Q e f a b c := by
  obtain ⟨na,sc⟩ := row_scaled p anc l r
  obtain ⟨_,m,mo,ma,mx⟩ := ((point_scale p _ _ _).mpr sc).resolve_left
    (fun h => na (h.1.symm ▸ p.origin))
  obtain ⟨_,uv,h⟩ := k
  have sum := (p.incidence.projective_plus p.moves _ _ _).mp h
  obtain ⟨_,at'⟩ := p.product sc.1 uv.1
  obtain ⟨_,ab⟩ := p.product sc.1 sum.1
  have newForm := form_translation p l (pair_left p m mo ma mx uv at') s
    (p.left_dist sum (p.unit_right sc.1) at' ab)
  obtain ⟨_,_,_,only⟩ := form_value p true x w
  exact ((only _ newForm).trans (only _ g).symm) ▸ ab

theorem other_shift (p : Spine Q e f o) (h : IntrinsicSum Q y v o)
    (t : Projective.form Q e false x y b) (k : Projective.form Q e true x v c) :
    b=c := by
  obtain ⟨_,l,r⟩ := t
  obtain ⟨_,g,s⟩ := k
  have m := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨_,sum⟩ := m.sum_exists p.origin l.1 g.1
  obtain rfl := pair_unique p (add_second p h l g sum) (pair_origin p x)
  have q := (plus _ _ _).mp s
  obtain ⟨_,total⟩ := m.sum_exists p.origin l.1 q.1
  have eq := p.plus_assoc sum (m.commute p.origin q)
    (m.commute p.origin (m.plus_zero (.inl rfl) p.origin)) total
  exact m.cancel p.origin ((plus _ _ _).mp r) (eq.symm ▸ total)

#print axioms chart_form_product
#print axioms other_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
