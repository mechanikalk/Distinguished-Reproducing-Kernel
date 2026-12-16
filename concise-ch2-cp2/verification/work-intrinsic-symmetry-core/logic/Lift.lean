namespace Concise.Extraction
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- One constant-quantifier instance for each inhabited proposition. -/
def liftTest : Prop :=
  ∀ P : Prop, P → (∀ _ : PLift P, P) = P

theorem lift_of_constant (sm : raw15.{1}) : liftTest :=
  fun P p => @sm P (PLift P) ⟨⟨p⟩⟩

/-- Only stability for the displayed self-implication equations is needed. -/
def liftStable : Prop :=
  ∀ P : Prop, (¬¬((∀ _ : PLift P, P) = P)) → (∀ _ : PLift P, P) = P

theorem from_stable (s : stableEq.{u}) : liftStable := by
  intro P den
  let A := (∀ _ : PLift P, P)
  have e : ULift.up.{u} A = ULift.up.{u} P :=
    s (fun no => den (fun eq => no (congrArg ULift.up eq)))
  exact congrArg ULift.down e

theorem eliminate (l : liftTest) (s : liftStable) (P : Prop) (nn : ¬¬P) : P :=
  Eq.mp (s P (fun no => nn (fun p => no (l P p)))) (fun p => p.down)

theorem excluded (l : liftTest) (s : liftStable) : ∀ P : Prop, P ∨ ¬P :=
  fun P => eliminate l s _ (fun no => no (.inr (fun p => no (.inl p))))

theorem excluded_stable (em : ∀ P : Prop, P ∨ ¬P) : liftStable :=
  fun _ nn => (em _).resolve_right nn

theorem division_iff (l : liftTest) :
    pending120.{u} ↔ (∀ P : Prop, P ∨ ¬P) :=
  ⟨fun q => excluded l (from_stable (division_stable q)),
    fun em => division_of_split (fun {_} x y => em (x=y))⟩

theorem nine_iff (l : liftTest) :
    nine.{u} ↔ pointwise.{1,u+1} ∧ (∀ P : Prop, P ∨ ¬P) := by
  constructor
  · intro n
    exact ⟨(nine_exact.mp n).1,excluded l (from_stable (nine_alternate.mp n).2.1)⟩
  rintro ⟨fe,em⟩
  exact nine_exact.mpr ⟨fe,fun {_} x y => em (x=y)⟩

/-- No additional universe instances or returned table are needed. -/
theorem historical_em (data : historical.{u,v,w}) : ∀ P : Prop, P ∨ ¬P := by
  have d : splitEq.{0} := lower_split (compression_lower (compression.mp data)).1
  exact excluded (lift_of_constant data.1.2.1) (fun _ nn => (d _ _).resolve_right nn)

theorem nine_bits (s : OrbitSource K e f o) (l : liftTest) :
    nine.{u} ↔ pointwise.{1,u+1} ∧ BitCoverage K :=
  (nine_iff l).trans (and_congr Iff.rfl s.coverage_iff.symm)

theorem full_bits (s : OrbitSource K e f o) (data : historical.{u,v,w}) (P : Prop) :
    ∃ x, ReadsBit K P x ∧ ∀ y, ReadsBit K P y → y=x := by
  obtain ⟨x,r⟩ := (s.readable P).mpr (historical_em data P)
  exact ⟨x,r,fun _ h => s.unique_bit h r⟩

theorem actual (s : OrbitSource K e f o) (data : historical.{u,v,w}) (A : Prop → X → Prop) :
    assigns K A ↔ ∀ P x, A P x ↔ ReadsBit K P x := by
  have em := historical_em data
  have t (P : Prop) (x : X) : ReadsBit K (¬¬P) x ↔ ReadsBit K P x := by
    have e : (¬¬P) ↔ P := ⟨fun nn => (em P).resolve_right nn,fun p n => n p⟩
    exact ⟨fun r => r.convert e,fun r => r.convert e.symm⟩
  apply Iff.trans (normalized s A)
  exact ⟨fun h P x => (h.2 P x).trans (t P x),
    fun h => ⟨fun P => em (¬P),fun P x => (h P x).trans (t P x).symm⟩⟩

/-- Observe a sentence only through the families of implications it supports. -/
def profile (P : Prop) : Prop → Prop := fun R => ∀ _ : PLift P, R

theorem small_ext (vec : raw23.{1,u+1}) : pointwise.{1,1} := by
  have ext : pointwise.{1,u+1} := logic23obstruction.mp (function_logical vec)
  intro α β f g eq
  have h : (fun i => ULift.up.{u} (f i)) = (fun i => ULift.up.{u} (g i)) :=
    ext fun i => congrArg ULift.up (eq i)
  exact congrArg (fun t : (i : α) → ULift.{u} (β i) => fun x => (t x).down) h

theorem profile_exact (data : historical.{u,v,w}) (P Q : Prop) :
    profile P = profile Q ↔ (P ↔ Q) := by
  constructor
  · intro eq
    have read {R S : Prop} (h : profile R = profile S) (r : R) : S :=
      Eq.mpr (congrArg (fun F : Prop → Prop => F S) h)
        (show profile S S from fun t => t.down) (show PLift R from ⟨r⟩)
    exact ⟨read eq,read eq.symm⟩
  intro iff
  have em := historical_em data
  obtain ⟨_,sm,_,_,_,_,vec,allB⟩ := data.1
  have ext : pointwise.{1,1} := small_ext vec
  apply ext
  intro R
  have vacant' {T : Prop} (nt : ¬T) : profile T R = (true=true) := by
    apply Eq.trans _ (@allB (PLift T) (fun _ => false) []).symm
    exact quantified ext (fun i => (nt i.down).elim)
  rcases em P with p|p
  · exact (@sm R (PLift P) ⟨⟨p⟩⟩).trans (@sm R (PLift Q) ⟨⟨iff.mp p⟩⟩).symm
  exact (vacant' p).trans (vacant' (fun q => p (iff.mpr q))).symm

theorem profile_reflection (data : historical.{u,v,w}) :
    (∀ P Q, profile P = profile Q → P=Q) ↔ propEquality :=
  ⟨fun r P Q t => r _ _ ((profile_exact data _ _).mpr t),
    fun pe P Q t => pe _ _ ((profile_exact data _ _).mp t)⟩

end Concise.Extraction
