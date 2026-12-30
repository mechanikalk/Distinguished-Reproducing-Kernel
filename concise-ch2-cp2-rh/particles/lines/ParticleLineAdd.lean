import ParticleLineRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {F' G' H' : X → X → Prop}
variable {e o f i j k l m n r t x : X}

/-- For a product attained in the span, both the scaling order and
    the transverse exponent add. The same motion tests both factors. -/
theorem particle_line_add (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K i F') (sg : PowerSpace Q e o K j G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H')
    (wf : AxisWeight Q e o K L m F') (wg : AxisWeight Q e o K L n G')
    (ij : IntrinsicSum Q i j k) (mn : IntrinsicSum Q m n l) :
    PowerSpace Q e o K k H' ∧ AxisWeight Q e o K L l H' := by
  refine ⟨⟨sh,particle_product_power w kc two three sf sg sh prod ij⟩,?_⟩
  intro R kr lr fix s phase
  obtain ⟨p,mp,gainF⟩ := wf R kr lr fix s phase
  obtain ⟨q,nq,gainG⟩ := wg R kr lr fix s phase
  obtain ⟨h,pq,_⟩ := am_total w (rpow_axis w mp) q
  refine ⟨h,rpow_add w mp nq mn pq,?_⟩
  intro x y c d xy hc hd
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg.1 x).1
  obtain ⟨u,fu⟩ := (particle_span w kc two three sf.1 y).1
  obtain ⟨v,gv⟩ := (particle_span w kc two three sg.1 y).1
  exact aq_quad w (gainF x y a u xy fa fu) (gainG x y b v xy gb gv) pq
    (prod x a b c fa gb hc) (prod y u v d fu gv hd)

/-- A common unit reading witnesses the unit value of the product. -/
theorem particle_line_unit_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (prod : SectionProduct Q e o F' G' H') (fx : F' x e) (gx : G' x e) :
    H' x e := by
  obtain ⟨c,hc⟩ := (particle_span w kc two three sh x).1
  have ce := am_congr w (prod x e e c fx gx hc) am_one_left am_refl am_refl
  exact particle_section_rows w kc sh hc ce

#print axioms particle_line_add
#print axioms particle_line_unit_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
