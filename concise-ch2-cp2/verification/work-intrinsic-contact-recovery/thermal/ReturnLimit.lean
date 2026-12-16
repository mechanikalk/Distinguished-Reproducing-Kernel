import thermal.ReturnStages

/-! Finite production, the least closed domain, and limits of the inference. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

variable {S T : X → Prop} {j n : Nat}

/-- Closed domains all contain the outputs generated from the origin.
    This formula needs no external clock. -/
def Reach (K : X → X → X → Prop) (x : X) :=
  ∀ S : X → Prop, (∀ z, Origin (Links K) z → S z) →
    (∀ a b c, S a → S b → K a b c → S c) → S x

theorem least_step :
    (∀ z, Step K S z → T z) ↔
    (∀ z, S z → T z) ∧ (∀ a b c, S a → S b → K a b c → T c) := by
  constructor
  · intro h
    exact ⟨fun z hz => h z (.inl hz),fun a b c ha hb k => h c (.inr ⟨a,b,ha,hb,k⟩)⟩
  rintro ⟨keep,add⟩ z (old|⟨a,b,ha,hb,k⟩)
  · exact keep z old
  exact add a b z ha hb k

theorem later (le : j ≤ n) (hx : Stage K j x) : Stage K n x := by
  induction le with
  | refl => exact hx
  | step _ ih => exact Or.inl ih

theorem reaches : Reach K x ↔ ∃ n, Stage K n x := by
  constructor
  · intro r
    refine r (fun a => ∃ n, Stage K n a) (fun a ha => ⟨0,ha⟩) ?_
    rintro a b c ⟨j,hj⟩ ⟨n,hn⟩ k
    rcases Nat.le_total j n with l|l
    · exact ⟨n+1,Or.inr ⟨a,b,later l hj,hn,k⟩⟩
    exact ⟨j+1,Or.inr ⟨a,b,hj,later l hn,k⟩⟩
  rintro ⟨n,hx⟩ S start close
  induction n generalizing x with
  | zero => exact start x hx
  | succ n ih =>
    change Step K (Stage K n) x at hx
    rcases hx with old|⟨a,b,ha,hb,k⟩
    · exact ih old
    exact close a b x (ih ha) (ih hb) k

theorem fixed (K : X → X → X → Prop) (x : X) : Step K (Reach K) x ↔ Reach K x := by
  refine ⟨?_,fun v => .inl v⟩
  rintro (h|⟨a,b,ha,hb,k⟩)
  · exact h
  exact fun S start close => close a b x (ha S start close) (hb S start close) k

theorem whole (K : X → X → X → Prop) (x : X) : Step K (fun _ => True) x ↔ True :=
  ⟨fun _ => trivial,fun t => .inl t⟩

theorem starts (law : Repeat.Law K e f o) :
    (∀ x, Stage K 0 x ↔ x=o) ∧ K o o e ∧ (∀ z, K o o z → z=e) ∧
    (∀ x, Stage K 1 x ↔ x=o ∨ x=e) ∧ e≠o := by
  have eq : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  have q := Binary.reflect eq law
  have p := q.1.geometry.spine
  have ag := (Binary.unique q).mp ⟨eq,law⟩
  have mul := p.incidence.projective_times p.moves
  have ee := (mul e e e).mpr (p.unit_left (.inl rfl))
  have k : K o o e := (ag _ _ _).mpr
    ⟨e,p.origin_form o,(show Cube (Links K) e e e from ⟨e,ee,ee⟩)⟩
  have one := fun z v => datum_functional ((Repeat.criterion K).mp law).1.datum o o z e v k
  have init : ∀ x, Stage K 0 x ↔ x=o :=
    fun _ => ⟨fun h => p.pin h,fun h => h.symm ▸ p.origin⟩
  refine ⟨init,k,one,?_,fun he => p.unit (he.symm ▸ p.origin)⟩
  intro x
  change Step K (Stage K 0) x ↔ _
  constructor
  · rintro (old|⟨a,b,ha,hb,g⟩)
    · exact .inl ((init _).mp old)
    have ao := (init _).mp ha
    have bo := (init _).mp hb
    subst a
    subst b
    exact .inr (one _ g)
  rintro (rfl|rfl)
  · exact .inl p.origin
  exact .inr ⟨o,o,p.origin,p.origin,k⟩

/-- Nothing in the generation rule for stages can create the negative unit. -/
theorem proper_domain (law : Repeat.Law K e f o) :
    ∃ x, Plus (Links K) e f x e o ∧ ¬ Reach K x := by
  have q := Binary.reflect (Q:=Links K) (fun _ _ => Iff.rfl) law
  have p := q.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨x,ex⟩ := ops.solve p.origin (a:=e) (.inl rfl) (zero_axis p.origin)
  have xe := ops.commute p.origin ex
  refine ⟨x,xe,?_⟩
  intro reach
  obtain ⟨n,sx⟩ := reaches.mp reach
  obtain ⟨_,_,top⟩ := stage_bound law n
  exact Polar.no_return p q.1.geometry.anchor (top _ sx).1
    ((p.incidence.projective_plus p.moves _ _ _).mpr xe) p.origin

theorem no_recurrence (law : Repeat.Law K e f o) (lt : j < n) :
    ∃ x y z, Seen K (Stage K n) x y z ∧ ¬ Seen K (Stage K j) x y z := by
  obtain ⟨_,_,m,w,_,fresh,new,_⟩ := exact_return law j
  exact ⟨m,m,w,⟨later lt new.1,later lt new.2.1,later lt new.2.2.1,new.2.2.2⟩,
    fun old => fresh old.2.2.1⟩

/-- Any process going from the old points to a state containing all
    their comparison outputs must include a fresh point, even when
    more outputs than the least next step are allowed. -/
theorem forced (law : Repeat.Law K e f o) (n : Nat)
    (outputs : ∀ x y z, Stage K n x → Stage K n y → K x y z → T z) :
    ∃ m w, Stage K n m ∧ K m m w ∧ T w ∧ ¬ Stage K n w := by
  obtain ⟨_,_,m,w,sm,fresh,new,_⟩ := exact_return law n
  exact ⟨m,w,sm,new.2.2.2,outputs m m w sm sm new.2.2.2,fresh⟩

theorem from_contact (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) :
    let K := Dual Q e true
    (∃ o, Repeat.Law K e f o ∧ K o o e ∧ e≠o) ∧
    (∀ n, ∃ m w, Stage K n m ∧ ¬ Stage K n w ∧
      Seen (Common.Shared K e) (Stage K (n+1)) m m w) ∧
    (∀ x, Step K (Reach K) x ↔ Reach K x) ∧ (∃ x, ¬ Reach K x) ∧
    VerifiedBit K (∀ j n, j < n → ∃ x y z, Seen K (Stage K n) x y z ∧
      ¬ Seen K (Stage K j) x y z) := by
  intro K
  obtain ⟨o,b⟩ := Contact.recover h.1 h.2
  have law : Repeat.Law K e f o := (Binary.recover b).2
  obtain ⟨_,k,_,_,ne⟩ := starts law
  obtain ⟨x,_,absent⟩ := proper_domain law
  refine ⟨⟨o,law,k,ne⟩,?_,fixed K,⟨x,absent⟩,
    (Contact.verified h _).mpr (fun _ _ t => no_recurrence law t)⟩
  intro n
  obtain ⟨_,_,m,w,sm,fresh,_,new⟩ := exact_return law n
  exact ⟨m,w,sm,fresh,new⟩

#print axioms Reach
#print axioms least_step
#print axioms later
#print axioms reaches
#print axioms fixed
#print axioms whole
#print axioms starts
#print axioms proper_domain
#print axioms no_recurrence
#print axioms forced
#print axioms from_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
