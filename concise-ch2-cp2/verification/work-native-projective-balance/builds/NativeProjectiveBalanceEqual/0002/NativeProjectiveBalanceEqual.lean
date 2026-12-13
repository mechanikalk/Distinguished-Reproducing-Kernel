import NativeProjectiveBalanceRules
import NativeProjectiveBalancePencil

/-! A nonzero diagonal form is recovered by its reciprocal leg.
Two vanishing diagonal forms agree by uniqueness of the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Radial Origin Times)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y a b : X}

theorem reciprocal_separates (p : Spine Q e f o) (ra : Radial Q e a) (rb : Radial Q e b)
    (same : ∀ s, Times Q e f a s e ↔ Times Q e f b s e) : a=b := by
  rcases p.split ra with ha|na
  · rcases p.split rb with hb|nb
    · exact (p.pin ha).trans (p.pin hb).symm
    obtain ⟨s,_,ns,bs,_⟩ := p.two_sided_inverse rb nb
    exact p.cancel_right ns ((same s).mpr bs) bs
  obtain ⟨s,_,ns,as',_⟩ := p.two_sided_inverse ra na
  exact p.cancel_right ns as' ((same s).mp as')

theorem equal_of_pairs (d : Frame K e f o)
    (g : Projective.pairing (KernelEdges K) e x y o)
    (same : ∀ z, Projective.pairing (KernelEdges K) e x x z ↔
      Projective.pairing (KernelEdges K) e y y z) : EqualLegs K e f o x y := by
  have p := d.spine
  refine ⟨(other_iff p (pair_origin p x) g).mpr rfl,?_⟩
  obtain ⟨a,_,hx,_⟩ := form_value p true x x
  obtain ⟨z,pair,add⟩ := hx
  have hy : Projective.form (KernelEdges K) e true y y a := ⟨z,(same z).mp pair,add⟩
  have xx : Projective.form (KernelEdges K) e true x x a := ⟨z,pair,add⟩
  exact fun _ => (base_leg d xx).trans (base_leg d hy).symm

theorem equal_iff_frame (d : Frame K e f o) :
    EqualLegs K e f o x y ↔ Projective.pairing (KernelEdges K) e x y o ∧
      (∀ z, Projective.pairing (KernelEdges K) e x x z ↔
        Projective.pairing (KernelEdges K) e y y z) := by
  have p := d.spine
  refine ⟨?_,fun h => equal_of_pairs d h.1 h.2⟩
  rintro ⟨fixed,legs⟩
  constructor
  · obtain ⟨_,_,pair,_⟩ := pair_value p x y
    exact ((other_iff p (pair_origin p x) pair).mp fixed).symm ▸ pair
  obtain ⟨_,ra,hx,_⟩ := form_value p true x x
  obtain ⟨_,rb,hy,_⟩ := form_value p true y y
  obtain rfl := reciprocal_separates p ra rb
    (fun s => (base_leg d hx).symm.trans ((legs s).trans (base_leg d hy)))
  obtain ⟨_,xx,ax⟩ := hx
  obtain ⟨_,yy,ay⟩ := hy
  have add := p.incidence.projective_plus p.moves
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin ((add _ _ _).mp ax)
    ((add _ _ _).mp ay)
  exact probe_pair p ((probe_equal p xx yy).mpr eq)

theorem equal_iff (d : Frame K e f o) (_anc : Anchor (KernelEdges K) e) :
    EqualLegs K e f o x y ↔ Projective.pairing (KernelEdges K) e x y o ∧
      (∀ z, Projective.pairing (KernelEdges K) e x x z ↔
        Projective.pairing (KernelEdges K) e y y z) :=
  equal_iff_frame d

theorem equal_partner (d : Frame K e f o) (c : Abelian (KernelEdges K) e f) (x : X) :
    ∃ y, EqualLegs K e f o x y := by
  obtain ⟨y,g,same⟩ := right_partner d.spine c x
  exact ⟨y,equal_of_pairs d g same⟩

#print axioms reciprocal_separates
#print axioms equal_of_pairs
#print axioms equal_iff_frame
#print axioms equal_iff
#print axioms equal_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
