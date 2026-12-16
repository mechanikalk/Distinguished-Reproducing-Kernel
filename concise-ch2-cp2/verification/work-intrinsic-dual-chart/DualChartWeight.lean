import DualChartGram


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

/-- Read the positive radial weight using only the scalar axis and
    the reconstructed diagonal value b. -/
def dc_weight (Q : X → X → Prop) (e b a : X) :=
  (∃ z c, Projective.star Q e z c ∧ Projective.times Q e z c a) ∧
  ∃ w t, Projective.times Q e a a w ∧ Projective.plus Q e b t e ∧ Projective.times Q e w t e

theorem dc_weight_iff (r : ReturnsAt K e f o) :
    dc_weight (Links K) e b a ↔ SquareValue (Links K) e f a ∧
      ∃ w t, Times (Links K) e f a a w ∧ Plus (Links K) e f b t e ∧
        Times (Links K) e f w t e := by
  obtain ⟨p,anc,_⟩ := geometry r
  have mul := p.incidence.projective_times p.moves
  refine and_congr (exists_congr fun _ => exists_congr fun _ => and_congr
    ((projective_star_iff p).trans (conjugate_iff p anc)) (mul _ _ _)) ?_
  exact exists_congr fun _ => exists_congr fun _ => and_congr (mul _ _ _)
    (and_congr (p.incidence.projective_plus p.moves _ _ _) (mul _ _ _))

theorem dc_weight_unique (r : ReturnsAt K e f o)
    (ha : dc_weight (Links K) e h a) (hb : dc_weight (Links K) e h b) : a=b := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨sa,w,t,aa,ht,wt⟩ := (dc_weight_iff r).mp ha
  obtain ⟨sb,u,v,bb,hv,uv⟩ := (dc_weight_iff r).mp hb
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin ht hv
  obtain rfl := p.cancel_right (live_factors p
    ((p.incidence.projective_times p.moves _ _ _).mpr wt) p.unit).2 wt uv
  exact ordered_heat_root_unique p ab sa sb aa bb

theorem dc_weight_root (r : ReturnsAt K e f o)
    (sx : ProjectiveScale (Links K) e a u x) (uu : Projective.pairing (Links K) e u u b) :
    dc_root (Links K) e x a ↔ dc_weight (Links K) e b a := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  apply Iff.trans _ (dc_weight_iff r).symm
  constructor
  · intro rx
    obtain ⟨_,_,hx,_⟩ := form_value p true x x
    obtain ⟨sa,aa⟩ := (dc_root_iff r hx).mp rx
    obtain ⟨q,t,met,_⟩ := (signed_domains p anc o x).1
    obtain rfl := dc_ratio r rx sx uu met
    exact ⟨sa,_,t,aa,(Seed.moves p.incidence p.moves).commute p.origin
      (norm_compact p anc ab met).2.2,(base_spread p anc hx).mp ⟨b,met⟩⟩
  rintro ⟨sa,w,t,aa,bt,wt⟩
  obtain ⟨n,bw⟩ := p.product uu.1 (product_axis aa)
  have xx := dc_gram p ab sx sx (norm_square_fixed p sa) uu aa (ab bw)
  have sum := p.right_dist ((Seed.moves p.incidence p.moves).commute p.origin bt)
    (ab wt) bw (p.unit_left (product_axis aa))
  exact (dc_root_iff r (show Projective.form (Links K) e true x x w from
    ⟨n,xx,(p.incidence.projective_plus p.moves _ _ _).mpr sum⟩)).mpr ⟨sa,aa⟩

#print axioms dc_weight
#print axioms dc_weight_iff
#print axioms dc_weight_unique
#print axioms dc_weight_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
