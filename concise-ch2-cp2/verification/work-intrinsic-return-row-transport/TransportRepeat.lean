import TransportLiteral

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

theorem tl_transport (d : Equivalent Q N) (p : td_transport Q b x u) :
    td_transport N b x u :=
  fun k j s => (d x k).symm.trans ((p k j ((d.sum _ _ _).mpr s)).trans (d u j))

theorem tl_matched (d : Equivalent Q N) (p : tf_match Q v k x l) : tf_match N v k x l :=
  fun H J s i j ki lj => (d v i).symm.trans
    ((p H J (au_motion d.reverse s) i j ki lj).trans (d x j))

theorem tl_lift (d : Equivalent Q N) (p : tf_lift Q b x u v z) :
    tf_lift N b x u v z := by
  refine ⟨fun ox => (d.row _ _).mp (p.1 ((d.origin _).mpr ox)),?_⟩
  intro k j l xk kb
  have r := p.2 k j l ((d x k).mpr xk) ((d.sum _ _ _).mpr kb)
  exact ⟨fun t => tl_matched d (r.mp (tl_matched d.reverse t)),
    fun t => tl_matched d (r.mpr (tl_matched d.reverse t))⟩

theorem tl_carry (d : Equivalent Q N) (p : tf_return Q b x v z) :
    tf_return N b x v z := by
  rcases p with ⟨u,xu,r⟩|⟨bad,oz⟩
  · exact .inl ⟨u,tl_transport d xu,tl_lift d r⟩
  exact .inr ⟨fun ⟨u,t⟩ => bad ⟨u,tl_transport d.reverse t⟩,(d.origin _).mp oz⟩

/-- The transport table alone determines the original contact relation and
    reproduces the displacements, finite charts and variations at every label. -/
theorem tl_repeat (h : rows Q) :
    let N := tl_missing (translateAll Q)
    Equivalent Q N ∧ rows N ∧
      (∀ k b j, shiftBy N k b j ↔ shiftBy Q k b j) ∧
      (∀ b x u, translateAll N b x u ↔ translateAll Q b x u) ∧
      (∀ v k x l, matched N v k x l ↔ matched Q v k x l) ∧
      (∀ b x v z, variation N b x v z ↔ variation Q b x v z) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  have d := tl_decode h
  have n := au_marked d w
  exact ⟨d,rw_literal.mpr ⟨e,o,f,M,D,P,n⟩,
    fun _ _ _ => (tl_add n).trans ((d.sum _ _ _).symm.trans (tl_add w).symm),
    fun _ _ _ => (tl_chart n).trans (Iff.trans ⟨tl_transport d.reverse,tl_transport d⟩ (tl_chart w).symm),
    fun _ _ _ _ => tl_match.trans (Iff.trans ⟨tl_matched d.reverse,tl_matched d⟩ tl_match.symm),
    fun _ _ _ _ => (tl_variation n).trans
      (Iff.trans ⟨tl_carry d.reverse,tl_carry d⟩ (tl_variation w).symm)⟩

/-- A single relation simultaneously realizes all coherent answers.
    Candidate relations need no totality or uniqueness premise. -/
theorem tl_whole (h : rows Q) :
    ∃ o, Origin Q o ∧ coherent Q o (variation Q) ∧
      (∀ b x v, ∃ d, variation Q b x v d ∧ ∀ t, variation Q b x v t → SameRow Q t d) ∧
      (∀ R, coherent Q o R → ∀ b x u v d, translateAll Q b x u → R b x v d →
        variation Q b x v d) ∧
      (∀ b c a x u v d, shiftBy Q b c a → translateAll Q b x u →
        (variation Q a x v d ↔ ∃ z, variation Q c u v z ∧ variation Q b x z d)) ∧
      (∀ b c x u v d, shiftBy Q b c o → translateAll Q b x u →
        (variation Q b x v d ↔ variation Q c u d v)) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  have conv {b x v d : X} : variation Q b x v d ↔ tf_return Q b x v d := tl_variation w
  have law := th_supply w
  refine ⟨o,ra_origin w,(tl_law w).mpr ?_,?_,?_,?_,?_⟩
  · refine ⟨fun _ _ _ _ _ _ _ _ xu r =>
      law.1 _ _ _ _ _ _ _ _ xu (conv.mp r),?_,?_,?_⟩
    · intro b c a x u v d bc xu r
      obtain ⟨z,t,s⟩ := law.2.1 _ _ _ _ _ _ _ bc xu (conv.mp r)
      exact ⟨z,conv.mpr t,conv.mpr s⟩
    · exact fun _ _ _ _ _ _ _ bc xu p q =>
        law.2.2.1 _ _ _ _ _ _ _ bc xu (conv.mp p) (conv.mp q)
    exact fun _ _ _ _ _ _ bc xt p => conv.mpr (law.2.2.2 _ _ _ _ _ _ bc xt (conv.mp p))
  · intro b x v
    obtain ⟨d,t⟩ := tc_total w b x v
    exact ⟨d,conv.mpr t,fun _ r => tc_unique w (conv.mp r) t⟩
  · exact fun _ p _ _ _ _ _ xu r =>
      conv.mpr (th_include w ((tl_chart w).mp xu) ((tl_law w).mp p) r)
  · intro b c a x u v d bc xu
    apply Iff.trans conv
    apply Iff.trans (tc_compose w ((tl_add w).mp bc) ((tl_chart w).mp xu))
    exact ⟨fun ⟨z,p,q⟩ => ⟨z,conv.mpr p,conv.mpr q⟩,
      fun ⟨z,p,q⟩ => ⟨z,conv.mp p,conv.mp q⟩⟩
  intro b c x u v d bc xu
  exact conv.trans ((tc_inverse w ((tl_add w).mp bc) ((tl_chart w).mp xu)).trans conv.symm)

#print axioms tl_transport
#print axioms tl_matched
#print axioms tl_lift
#print axioms tl_carry
#print axioms tl_repeat
#print axioms tl_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
