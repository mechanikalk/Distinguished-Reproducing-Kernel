import FibreThermal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- At a different scale every indefinitely continued live motion
    escapes any finite list of diagonal labels. Only the finite list
    is traversed inductively. No infinite sequence is chosen. -/
theorem escapes (r : ReturnsAt K e f o) (off : ¬ K e e d)
    (live : ∀ a, S a → ¬ Origin (Links K) a)
    (go : ∀ a, S a → ∃ b, S b ∧ ∃ t, K t t d ∧ TurnExchange (Links K) e f t a b)
    {B : X → Prop} (finite : Release.Batch B) (rad : ∀ w, B w → Radial (Links K) e w)
    (sx : S x) :
    let step := fun a b => ∃ t, K t t d ∧ TurnExchange (Links K) e f t a b
    ∃ y w, S y ∧ K y y w ∧ ¬ B w ∧
      ∀ P : X → Prop, P x → (∀ a b, P a → step a b → P b) → P y := by
  intro step
  let reach := fun x y => ∀ P : X → Prop, P x → (∀ a b, P a → step a b → P b) → P y
  obtain ⟨U,fin,eq⟩ := finite
  have aux : (∀ w, U w → Radial (Links K) e w) →
      ∀ x, S x → ∃ y w, S y ∧ K y y w ∧ ¬ U w ∧ reach x y := by
    refine fin (fun V => (∀ w, V w → Radial (Links K) e w) →
      ∀ x, S x → ∃ y w, S y ∧ K y y w ∧ ¬ V w ∧ reach x y) ?_ ?_
    · intro _ a sa
      obtain ⟨w,_,ka,_⟩ := Release.rises r a
      exact ⟨a,w,sa,ka,id,fun _ h _ => h⟩
    intro V t ih axis a sa
    have rv := fun w hw => axis w (Or.inl hw)
    obtain ⟨b,w,sb,kb,out,ab⟩ := ih rv a sa
    rcases axis_split r.spine (Range.paired_output r kb) (axis t (.inr rfl)) with eq|ne
    · subst w
      obtain ⟨c,sc,bc⟩ := go b sb
      obtain ⟨z,u,sz,kz,no,cz⟩ := ih rv c sc
      refine ⟨z,u,sz,kz,?_,fun P h adv => cz P (adv b c (ab P h adv) bc) adv⟩
      rintro (old|same)
      · exact no old
      subst u
      obtain ⟨i,ki,move⟩ := bc
      have unit := return_unit r ki (live b sb) kb kz ⟨i,ki,move⟩ cz
      exact off (Range.copy_entry r ki unit
        (line_pair r.spine (.inl rfl) (adjoint_unit r.spine) (r.spine.unit_left (.inl rfl))))
    exact ⟨b,w,sb,kb,fun h => h.elim out ne,ab⟩
  obtain ⟨y,w,sy,ky,no,h⟩ := aux (fun w hw => rad w ((eq w).mpr hw)) x sx
  exact ⟨y,w,sy,ky,fun bw => no ((eq w).mp bw),h⟩

/-- A fixed resolution can see only finitely many generated labels.
    The motion itself may have infinitely many distinct point rows. -/
theorem visible_unit (r : ReturnsAt K e f o)
    (mark : Projective.Mark (Links K) e w)
    (sx : S x) (live : ∀ a, S a → ¬ Origin (Links K) a)
    (seen : ∀ a k, S a → K a a k → (∃ j, Growth.Stage K j k) ∧ History.Visible K e f w k)
    (go : ∀ a, S a → ∃ b, S b ∧ ∃ t, K t t d ∧ TurnExchange (Links K) e f t a b) :
    K e e d := by
  obtain ⟨n,num,_⟩ := History.stationary r mark
  obtain ⟨_,_,top⟩ := History.stage_max r n
  obtain ⟨g,_,ke,_⟩ := Release.rises r e
  obtain ⟨_,_,t,kt,_⟩ := go x sx
  rcases axis_split r.spine (Range.paired_output r ke) (Range.paired_output r kt) with eq|ne
  · exact eq ▸ ke
  have off : ¬ K e e d := fun kd => ne (datum_functional r.datum _ _ _ _ ke kd)
  obtain ⟨y,k,sy,ky,no,_⟩ := escapes r off live go (Release.enumerated (History.stage_listed r n))
    (fun a ha => (top a ha).1.radial) sx
  obtain ⟨⟨_,st⟩,vis⟩ := seen _ _ sy ky
  exact False.elim (no (History.visible_old r num st vis))

/-- Visibility in one fixed instrument on generated diagonal labels,
    with at least one internal continuation from each live state.
    Nothing in this test specifies a period or equal endpoint labels. -/
theorem visible_iff (r : ReturnsAt K e f o) (d : X) :
    (∃ (w : X) (S : X → Prop), Projective.Mark (Links K) e w ∧ (∃ a, S a) ∧
      (∀ a, S a → ¬ Origin (Links K) a) ∧
      (∀ a k, S a → K a a k → (∃ j, Growth.Stage K j k) ∧ History.Visible K e f w k) ∧
      ∀ a, S a → ∃ b, S b ∧ ∃ t, K t t d ∧ TurnExchange (Links K) e f t a b) ↔ K e e d := by
  constructor
  · rintro ⟨w,S,m,⟨a,h⟩,live,seen,go⟩
    exact visible_unit r m h live seen go
  intro unit
  have p := r.spine
  have se : Growth.Stage K 1 e := .inr ⟨o,o,p.origin,p.origin,r.1.1 o⟩
  have sd : Growth.Stage K 2 d := .inr ⟨e,e,se,se,unit⟩
  obtain ⟨w,_,kw,_⟩ := Release.rises r d
  have sw : Growth.Stage K 3 w := .inr ⟨d,d,sd,sd,kw⟩
  obtain ⟨_,_,top⟩ := History.stage_max r 3
  have vis := (History.visible_iff r kw).mpr (norm_refl p (Range.paired_output r kw))
  refine ⟨w,fun a => K a a d,(top w sw).1,⟨e,unit⟩,?_,?_,?_⟩
  · intro a ka zero
    exact p.unit ((Temperature.ball_compact_unit r unit).mp
      ((Temperature.ball_compact_unit r ka).mpr zero))
  · intro a k ka kk
    obtain rfl := datum_functional r.datum _ _ _ _ ka kk
    exact ⟨⟨2,sd⟩,vis⟩
  intro a ka
  obtain ⟨b,h⟩ := turn_total p (t:=e) (.inl rfl) a
  exact ⟨b,((exact_step r unit unit (.inl rfl)).2 a b a b d h h).mp ka,e,unit,h⟩

#print axioms escapes
#print axioms visible_unit
#print axioms visible_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
