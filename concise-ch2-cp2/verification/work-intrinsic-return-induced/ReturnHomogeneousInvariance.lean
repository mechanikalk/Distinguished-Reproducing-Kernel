import ReturnHomogeneousRecovery
import ReturnHomogeneousGram
import ReturnHomogeneousRescale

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
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


/-- The two normalized readings of a pair of arbitrary homogeneous triples
exist together exactly on the non-null domain. Each is fixed by the
adjoint and spread vanishes exactly at incidence. -/
theorem hg_domain (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (aa : hg_form Q e f s A A u) (bb : hg_form Q e f s B B v) :
    (¬ Origin Q u ∧ ¬ Origin Q v) ↔ ∃ q t, hg_read Q e f o s A B q t ∧
      (∀ x y, hg_read Q e f o s A B x y → x=q ∧ y=t) ∧
      Plus Q e f q t e ∧ Adjoint Q e f q q ∧ Adjoint Q e f t t ∧
      (Origin Q t ↔ hg_form Q e f s A B o) := by
  have ops := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨nu,nv⟩
    obtain ⟨a,ra,ab⟩ := hg_value p s ha hb
    obtain ⟨b,rb,ba⟩ := hg_value p s hb ha
    have fu := hg_adj p aa aa
    have fv := hg_adj p bb bb
    have sym := hg_adj p ab ba
    obtain ⟨d,uv⟩ := p.product fu.1 fv.1
    obtain ⟨c,prod⟩ := p.product ra rb
    have nd := p.product_nonzero nu nv uv
    obtain ⟨t,rt,td,one⟩ := p.divide_right (product_axis uv) nd (product_axis prod)
    obtain ⟨q,sum⟩ := ops.solve p.origin rt (.inl rfl)
    have fd := fu.product p fv uv (comm uv)
    have fc := sym.product p (sym.reverse p) prod prod
    have ft := HistoricalGram.fixed_ratio p comm nd fd fc td
    have fq := HistoricalGram.complement_fixed p ft sum
    refine ⟨q,t,(hg_gram p comm ha hb aa bb ab ba uv prod).mpr ⟨nd,sum,td⟩,
      ?_,ops.commute p.origin sum,fq,ft,?_⟩
    · intro x y val
      obtain ⟨_,add,yd⟩ := (hg_gram p comm ha hb aa bb ab ba uv prod).mp val
      have eq := one y yd
      subst y
      exact ⟨ops.cancel p.origin add sum,rfl⟩
    apply (HistoricalGram.incidence p nd sym prod td).trans
    exact ⟨fun h => p.pin h ▸ ab, fun z => (hg_unique p ab z).symm ▸ p.origin⟩
  rintro ⟨_,_,⟨_,_,_,_,_,_,_,xx,yy,nx,ny,_⟩,_⟩
  exact ⟨hg_unique p xx aa ▸ nx,hg_unique p yy bb ▸ ny⟩

theorem hg_invariance (proof : Concise.ContactInput.datum Q) :
    ∃ (e o : X) (D : X → X → Prop) (Y : Type) (R : Y → Y → Prop)
      (G : X → Y → Prop) (E I O : Y),
      sc_pair Q D D ∧ Bridge (ProbeHit Q D) R G ∧ G e E ∧ G o O ∧
      Spine R E I O ∧ Anchor R E ∧ Abelian R E I ∧
      (∀ s A B u v, hg_vector R E A → hg_vector R E B →
        hg_form R E I s A A u → hg_form R E I s B B v →
        ((¬ Origin R u ∧ ¬ Origin R v) ↔ ∃ q t, hg_read R E I O s A B q t ∧
          (∀ x y, hg_read R E I O s A B x y → x=q ∧ y=t) ∧
          Plus R E I q t E ∧ Adjoint R E I q q ∧ Adjoint R E I t t ∧
          (Origin R t ↔ hg_form R E I s A B O))) ∧
      (∀ s A B q t U W k r, hg_read R E I O s A B q t →
        hg_project R E I O s A B U W k → hg_form R E I s U U r →
        ¬ Origin R r → hg_read R E I O s A U t q) ∧
      (∀ s A B U V a b q t, hg_scale R E I a A U → hg_scale R E I b B V →
        ¬ Origin R a → ¬ Origin R b →
        (hg_read R E I O s A B q t ↔ hg_read R E I O s U V q t)) ∧
      (∀ s A B U V q t, hg_star R E I A U → hg_star R E I B V →
        (hg_read R E I O s A B q t ↔ hg_read R E I O s U V q t)) ∧
      (∀ x y, ∃ a b c d, Grid R E I a b x ∧ Grid R E I c d y ∧
        ∀ s q t, Projective.metric R E s x y q t ↔ hg_read R E I O s (E,a,b) (E,c,d) q t) := by
  obtain ⟨e,o,D,Y,R,G,E,I,O,pair,bridge,de,dz,p,anc,comm,_,met⟩ := hg_from_return proof
  exact ⟨e,o,D,Y,R,G,E,I,O,pair,bridge,de,dz,p,anc,comm,
    fun _ _ _ _ _ => hg_domain p comm,
    fun _ _ _ _ _ _ _ _ _ => hg_projection_identity p,
    fun _ _ _ _ _ _ _ _ _ => hg_rescaling p comm,
    fun _ _ _ _ _ _ _ => hg_star_read p comm,met⟩

#print axioms hg_domain
#print axioms hg_invariance

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
