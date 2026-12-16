import ReturnCalSolution
import ReturnCalModels
import ReturnFibreHeight


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {s : X}

/-- Matching the two spreads fixes the squared numerator when its
    scalar is self-adjoint. No equality of compact labels is used. -/
theorem fr_offset (r : ReturnsAt K e f o)
    (hy : Projective.form (Links K) e true y y b)
    (hx : Projective.form (Links K) e true x x a)
    (hu : Projective.form (Links K) e true y x u)
    (fu : Adjoint (Links K) e f u u) (oy : ReadS K o y s) (yx : ReadS K y x s) :
    Times (Links K) e f u u a := by
  obtain ⟨p,anc,ab,val⟩ := geometry r
  obtain ⟨_,z,⟨_,h,_,g,mul⟩,_,inv,_,form,_,star,_,prod,div,_⟩ :=
    ((read_both p anc ab true val).2 _ _ _).mp yx
  obtain ⟨_,_,_,uy⟩ := form_value p true y y
  obtain ⟨_,_,_,ux⟩ := form_value p true x x
  obtain ⟨_,_,_,uu⟩ := form_value p true y x
  have times := p.incidence.projective_times p.moves
  have den : Times (Links K) e f b a z :=
    ((uy _ h).trans (uy _ hy).symm) ▸ ((ux _ g).trans (ux _ hx).symm) ▸ (times _ _ _).mp mul
  obtain rfl := (uu _ form).trans (uu _ hu).symm
  have adj := (conjugate_iff p anc).mp ((projective_star_iff p).mp star)
  obtain rfl := adjoint_unique p adj fu
  have eq := (ca_fraction p ab den ((times _ _ _).mp inv) ((times _ _ _).mp div)).mp
    ((fr_base r hy).mp oy)
  exact eq ▸ (times _ _ _).mp prod

/-- If 1+a were the opposite of b = 1+a²+N(c), then
    b+1 ≤ (b+1)² = a² ≤ b. This contradicts strictness of b < b+1. -/
theorem fr_no_minus (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (gy : Grid Q e f a c y) (fa : Adjoint Q e f a a)
    (ea : Plus Q e f e a u) (hy : Projective.form Q e true y y b) :
    ¬ Plus Q e f u b o := by
  intro ub
  have op := Seed.moves p.incidence p.moves
  have sb := ca_height p anc hy
  have rb := (norm_square_fixed p sb).1
  obtain ⟨t,be⟩ := op.sum_exists p.origin rb (.inl rfl)
  obtain ⟨_,ta⟩ := op.sum_exists p.origin be.1 fa.1
  obtain rfl := p.plus_assoc be ea ta (op.commute p.origin ub)
  obtain ⟨_,aa⟩ := p.product fa.1 fa.1
  obtain ⟨_,tt⟩ := p.product be.1 be.1
  obtain rfl := (ordered_heat_square_sign p ab tt aa).mpr (.inr ta)
  have st := square_sum p anc sb (unit_square p) be
  have td := norm_mul p (unit_central ab) st (p.unit_right be.1) tt
    ⟨b,sb,op.commute p.origin be⟩
  obtain ⟨_,cd⟩ := adjoint_exists p gy.2.1
  obtain ⟨k,ck⟩ := p.product cd.radial cd.1
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (product_axis aa) (product_axis ck)
  obtain ⟨_,pair,add⟩ := hy
  obtain rfl := pair_unique p pair (pair_grid p gy gy fa cd aa ck sum)
  have en := (p.incidence.projective_plus p.moves _ _ _).mp add
  have tn := norm_trans p anc td ⟨k,⟨_,_,cd,ck⟩,sum⟩
  have tb := norm_trans p anc tn ⟨e,unit_square p,op.commute p.origin en⟩
  exact (norm_strict p be).mpr p.unit (norm_antisymm p ⟨e,unit_square p,be⟩ tb)

/-- Every metric witness at the unit gives either a genuinely
    asymmetric compact reading or the full calibrated comparison. -/
theorem fr_at_unit (r : ReturnsAt K e f o) (oy : ReadS K o y s) (ye : ReadS K y e s)
    (ss : Times (Links K) e f s s t) (ot : ReadS K o e t) :
    (∃ u v a b, K u v a ∧ K v u b ∧ a≠b) ∨ ∃ l, ca_leg K o e y l := by
  obtain ⟨p,anc,ab,val⟩ := geometry r
  obtain ⟨a,c,gy⟩ := p.cover y
  obtain ⟨d,ad⟩ := adjoint_exists p gy.1
  rcases axis_split p gy.1 ad.1 with eq|ne
  · subst d
    obtain ⟨b,_,hy,_⟩ := form_value p true y y
    obtain ⟨v,_,he,_⟩ := form_value p true e e
    obtain ⟨u,ea⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) gy.1
    have fu := (adjoint_unit p).add p ad ea ea
    have hu : Projective.form (Links K) e true y e u :=
      ⟨a,(frame_pairings p gy).1,(p.incidence.projective_plus p.moves _ _ _).mpr ea⟩
    have uu := fr_offset r hy he hu fu oy ye
    have bb := fr_height r hy he oy ot ss
    have ub := ((ordered_heat_square_sign p ab uu bb).mp rfl).resolve_right
      (fr_no_minus p anc ab gy ad ea hy)
    obtain ⟨l,_,yy,_⟩ := rises r y
    have cube := Range.returned_form r yy hy
    exact .inr ⟨l,(val _ _ _).mpr ⟨u,hu,ub.symm ▸ cube⟩,yy,s,oy,ye⟩
  exact .inl (positive_sample_move r ad ne)

#print axioms fr_offset
#print axioms fr_no_minus
#print axioms fr_at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
