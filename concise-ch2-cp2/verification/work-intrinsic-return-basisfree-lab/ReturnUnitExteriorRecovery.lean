import ReturnUnitExteriorRiesz
import ReturnUnitAffine
import ReturnCorChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open HistoricalGram

namespace UnitExterior
variable {s : mg_side Q e f} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


/-- The normalized reading survives a common nonzero change of volume,
which multiplies both poles by the adjoint of the volume factor. -/
theorem polarLineSpread_volume_independent (p : Spine Q e f o) (comm : Abelian Q e f)
    {U' V' : X × X × X} (l : pole Q e f s A B U) (r : pole Q e f s C F V)
    (adj : Adjoint Q e f a b) (na : ¬ Origin Q a) (sc : hg_scale Q e f b U U')
    (sd : hg_scale Q e f b V V') :
    polar Q e f o s A B C F q t ↔ mg_read Q e f o s U' V' q t :=
  (polar_iff p l r).trans (mg_rescaling p comm sc sd (adj.live p na) (adj.live p na))

/-- One recovered chart supports both signs. Every homogeneous pair
has a unique constructed pole and every quadruple has an exterior pairing.
The projection readings exist exactly on the non-null determinant domain. -/
theorem exterior_from_return (proof : Concise.ContactInput.datum Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E I O : Y),
      cor_chart Q R E I O ∧
      (∃ l r : mg_side R E I, l.val=E ∧ Plus R E I E r.val O ∧ l ≠ r ∧
        (∀ z : mg_side R E I, z=l ∨ z=r) ∧
        (∀ x y z, rf_value R (Deflect R E) E x y z ↔
          ∃ a b, mg_affine R E I l x y a ∧ Times R E I a a b ∧ Times R E I a b z) ∧
        (∀ x y z, rf_partner R (Deflect R E) E x y z ↔
          ∃ a b c, mg_affine R E I r x y a ∧ Times R E I a a b ∧ Times R E I a b c ∧
            NativeIncidencePlane.Reciprocal R E I c z)) ∧
      (∀ x y, ∃ a b c d, Grid R E I a b x ∧ Grid R E I c d y ∧
        ∀ s q t, mg_measure R E I s x y q t ↔ mg_read R E I O s (E,a,b) (E,c,d) q t) ∧
      (∀ s A B, hg_vector R E A → hg_vector R E B →
        ∃ U, pole R E I s A B U ∧ hg_vector R E U ∧ (∀ V, pole R E I s A B V → V=U) ∧
          (∀ V, hg_vector R E V → (∀ C u, hg_vector R E C → volume R E I A B C u →
            mg_form R E I s C V u) → V=U) ∧
          mg_form R E I s A U O ∧ mg_form R E I s B U O ∧
          (∀ C u, hg_vector R E C → (mg_form R E I s C U u ↔ volume R E I A B C u)) ∧
          (∀ u, mg_form R E I s U U u ↔ pairing R E I s A B A B u)) ∧
      (∀ s A B C F, hg_vector R E A → hg_vector R E B → hg_vector R E C → hg_vector R E F →
        (∃ a, pairing R E I s A B C F a ∧ ∀ b, pairing R E I s A B C F b → b=a) ∧
        (∀ U V a, pole R E I s A B U → pole R E I s C F V →
          (mg_form R E I s U V a ↔ pairing R E I s C F A B a)) ∧
        (∀ q t, polar R E I O s A B C F q t ↔ eta R E I s A B C F t ∧ Plus R E I t q E) ∧
        (∀ u v, pairing R E I s A B A B u → pairing R E I s C F C F v →
          ((¬ Origin R u ∧ ¬ Origin R v) ↔ ∃ q t, polar R E I O s A B C F q t ∧
            (∀ i j, polar R E I O s A B C F i j → i=q ∧ j=t) ∧
            Plus R E I q t E ∧ Adjoint R E I q q ∧ Adjoint R E I t t)) ∧
        (∀ L M J N A' B' C' F' a b q t,
          transform R E I L M A B A' B' → minor R E I L M a → ¬ Origin R a →
          transform R E I J N C F C' F' → minor R E I J N b → ¬ Origin R b →
          (polar R E I O s A B C F q t ↔ polar R E I O s A' B' C' F' q t))) := by
  obtain ⟨Y,R,E,I,O,chart⟩ := cor_present proof
  have p := chart.1.1.spine
  have comm : Abelian R E I := cx_ab chart.1
  refine ⟨Y,R,E,I,O,chart,?_,?_,?_,?_⟩
  · obtain ⟨l,r,pos,neg,ne,both⟩ := mg_sides chart.1
    exact ⟨l,r,pos,neg,ne,both,fun _ _ _ => mg_first chart.1 pos,fun _ _ _ => mg_second chart.1 neg⟩
  · intro x y
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,_,h⟩ := p.cover y
    exact ⟨_,_,_,_,g,h,fun _ _ _ => mg_metric chart.1 g h⟩
  · intro s A B ha hb
    obtain ⟨_,l,one⟩ := pole_value p s ha hb
    have h := incident p comm ha hb l
    exact ⟨_,l,pole_vector l,one,
      fun _ hv g => one _ ((riesz_iff_pole p comm ha hb hv).mp g),h.1,h.2,fun _ _ hc => corrected_riesz p comm ha hb hc l,
      fun _ => pole_norm p comm ha hb l⟩
  intro s A B C F ha hb hc hf
  obtain ⟨_,_,g⟩ := pairing_value p s ha hb hc hf
  exact ⟨⟨_,g,fun _ h => pairing_unique p h g⟩,
    fun _ _ _ l r => mixed_lagrange p comm ha hb hc hf l r,
    fun _ _ => polarLineSpread_formula p comm ha hb hc hf,
    fun _ _ => line_domain p comm ha hb hc hf,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => polarLineSpread_basis_change p comm ha hb hc hf⟩

#print axioms polarLineSpread_volume_independent
#print axioms exterior_from_return

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
