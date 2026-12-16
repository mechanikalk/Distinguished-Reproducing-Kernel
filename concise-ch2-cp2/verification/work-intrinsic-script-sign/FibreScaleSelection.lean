import FibreEscape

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

/-- Ordinary return already determines which scalar diagonal class
    permits continued motion at fixed resolution. The first two
    diagonal outputs and the response curve of the unit follow. -/
theorem selected_scale (r : ReturnsAt K e f o) :
    let Q := Links K
    let persistent := fun d => ∃ (w : X) (S : X → Prop), Projective.Mark Q e w ∧ (∃ a, S a) ∧
      (∀ a, S a → ¬ Origin Q a) ∧
      (∀ a k, S a → K a a k → (∃ j, Growth.Stage K j k) ∧ History.Visible K e f w k) ∧
      ∀ a, S a → ∃ b, S b ∧ ∃ t, K t t d ∧ TurnExchange Q e f t a b
    ∃ d h k, K o o e ∧ K e e d ∧ Plus Q e f e e h ∧ Plus Q e f h h k ∧ Plus Q e f k k d ∧
      (∀ z, persistent z ↔ z=d) ∧
      (∀ n w, Temperature.Weight K e f e n w ↔
        ∃ v, NativeIncidencePlane.Power Q e f d n v ∧ Times Q e f v w e) ∧
      ∀ t, K t t d → Radial Q e t →
        (∀ x, ∃ y, TurnExchange Q e f t x y) ∧
        ∀ a b c u z, TurnExchange Q e f t a b → TurnExchange Q e f t c u → (K a c z ↔ K b u z) := by
  intro Q persistent
  obtain ⟨h,k,d,two,four,eight,zero,unit,curve⟩ := Temperature.first r
  refine ⟨d,h,k,zero,unit,two,four,eight,?_,curve,fun _ => exact_step r unit⟩
  intro z
  exact (visible_iff r z).trans ⟨fun kz => datum_functional r.datum _ _ _ _ kz unit,
    fun eq => eq.symm ▸ unit⟩

/-- At the selected scale the intrinsic reversal test forces a phase.
    Even the nonzero condition follows from the same diagonal. -/
theorem sign_at_unit (r : ReturnsAt K e f o) (ki : K i i d) (unit : K e e d)
    (anti : ∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z)
    (opp : HalfTurn (Links K) i j) : Cycle.OrthogonalOutputs K i j := by
  have p := r.spine
  have ij := (reversal_iff r).mp anti
  obtain ⟨u,prod⟩ := p.product ij.radial ij.1
  have ee := line_pair p (.inl rfl) (adjoint_unit p) (p.unit_left (.inl rfl))
  obtain rfl := radius_eq r ki unit (line_pair p ij.radial ij prod) ee
  exact (Cycle.output_iff r).mpr ⟨ij,prod,half_plus p ij.radial opp⟩

/-- A specific opposite direction supports an indefinitely continuing
    motion with visible history labels precisely when it is a unit
    phase. Neither a closed path nor a period is part of the test. -/
theorem persistence_iff (r : ReturnsAt K e f o) (i j : X) :
    let Q := Links K
    ((∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z) ∧ HalfTurn Q i j ∧
      ∃ (w : X) (S : X → Prop), Projective.Mark Q e w ∧ (∃ a, S a) ∧
        (∀ a, S a → ¬ Origin Q a) ∧
        (∀ a k, S a → K a a k → (∃ n, Growth.Stage K n k) ∧ History.Visible K e f w k) ∧
        ∀ a, S a → ∃ b, S b ∧ TurnExchange Q e f i a b) ↔ Cycle.OrthogonalOutputs K i j := by
  intro Q
  constructor
  · rintro ⟨anti,opp,w,S,m,⟨a,h⟩,live,seen,go⟩
    obtain ⟨d,_,ki,_⟩ := Release.rises r i
    apply sign_at_unit r ki _ anti opp
    apply visible_unit r m h live seen
    intro x sx
    obtain ⟨y,sy,xy⟩ := go x sx
    exact ⟨y,sy,i,ki,xy⟩
  intro test
  have p := r.spine
  obtain ⟨ij,_,s⟩ := (Cycle.output_iff r).mp test
  obtain ⟨all,keep,_⟩ := (exchange_operator r).mp ((Cycle.phase_iff r).mp ⟨j,test⟩)
  obtain ⟨d,_,unit,_⟩ := Release.rises r e
  have se : Growth.Stage K 1 e := .inr ⟨o,o,p.origin,p.origin,r.1.1 o⟩
  have sd : Growth.Stage K 2 d := .inr ⟨e,e,se,se,unit⟩
  obtain ⟨w,_,kw,_⟩ := Release.rises r d
  have sw : Growth.Stage K 3 w := .inr ⟨d,d,sd,sd,kw⟩
  obtain ⟨_,_,top⟩ := History.stage_max r 3
  refine ⟨(reversal_iff r).mpr ij,half_of_sum p s,w,fun a => K a a d,
    (top w sw).1,⟨e,unit⟩,?_,?_,?_⟩
  · intro a ka zero
    exact p.unit ((Temperature.ball_compact_unit r unit).mp
      ((Temperature.ball_compact_unit r ka).mpr zero))
  · intro a k ka kk
    obtain rfl := datum_functional r.datum _ _ _ _ ka kk
    exact ⟨⟨2,sd⟩,(History.visible_iff r kw).mpr (norm_refl p (Range.paired_output r kw))⟩
  intro a ka
  obtain ⟨b,h⟩ := all a
  exact ⟨b,(keep a b a b d h h).mp ka,h⟩

/-- The two-step and four-step conclusions are outputs, now at every
    point with every intermediate representative allowed. -/
theorem recovered_cycle (r : ReturnsAt K e f o)
    (anti : ∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z)
    (opp : HalfTurn (Links K) i j)
    (mark : Projective.Mark (Links K) e w)
    (sx : S x) (live : ∀ a, S a → ¬ Origin (Links K) a)
    (seen : ∀ a k, S a → K a a k → (∃ n, Growth.Stage K n k) ∧ History.Visible K e f w k)
    (go : ∀ a, S a → ∃ b, S b ∧ TurnExchange (Links K) e f i a b) :
    let Q := Links K
    let A := TurnExchange Q e f i
    i≠j ∧ K i j o ∧
    (∀ a, ∃ b, A a b) ∧ (∀ a b c d t, A a b → A c d → (K a c t ↔ K b d t)) ∧
    (∀ a b c d u v, A a b → A c d → Projective.pairing Q e b c u →
      Projective.pairing Q e a d v → Plus Q e f u v o) ∧
    (∀ a z, (∃ b, A a b ∧ A b z) ↔ IntrinsicSum Q a z o) ∧
    (∀ a z, (∃ b c d, A a b ∧ A b c ∧ A c d ∧ A d z) ↔ SameRow Q a z) ∧
    ∀ L, OrbitMeasure K L → (∀ t, TablePhase L t ↔ t=i ∨ t=j) ∧ DrawFormulas L i ∧ DrawFormulas L j := by
  intro Q A
  have h := (persistence_iff r i j).mp ⟨anti,opp,w,S,mark,⟨x,sx⟩,live,seen,go⟩
  obtain ⟨_,_,_,zero⟩ := (Cycle.loop_iff r).mpr ((Cycle.output_iff r).mp h)
  obtain ⟨total,keep,sk⟩ := (exchange_operator r).mp ((Cycle.phase_iff r).mp ⟨j,h⟩)
  exact ⟨(Cycle.orientations r h).1,zero,total,keep,sk,fun _ _ => exchange_twice r h,
    fun _ _ => exchange_four r h,fun _ g => (RootCell.orientations r h g).2⟩

#print axioms selected_scale
#print axioms sign_at_unit
#print axioms persistence_iff
#print axioms recovered_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
