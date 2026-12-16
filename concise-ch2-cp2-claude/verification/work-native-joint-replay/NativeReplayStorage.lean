import NativeReplayInteger

/-! A disjoint family of numeral registers can be added to a running plane.
Only the initial values are prescribed. Both signs preserve every reading,
and dropping the added cells recovers exactly the same observations. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.Replay
variable {X I J : Type} {Q R : X → X → Prop} {b c : Nat → Bool} {s t a g : Bool}
  {k j : X → X → X} {cells : I → X → X} {code : J → Nat}
  {p : Nat → PointState X I} {q r : Nat → PointState X (I ⊕ J)}

def project (v : PointState X (I ⊕ J)) : PointState X I :=
  ⟨v.e,v.f,fun i => v.cell (.inl i)⟩

theorem project_step {u v : PointState X (I ⊕ J)} (h : Step Q s u k v) :
    Step Q s (project u) k (project v) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i => h.2.2.2.2 (.inl i)⟩

def Stored (k j : X → X → X) (cells : I → X → X) (Q : X → X → Prop)
    (b : Nat → Bool) (s t : Bool) (code : J → Nat) (q : Nat → PointState X (I ⊕ J)) :=
  Runs k j (q 0).cell Q b s t q ∧ (∀ i x, (q 0).cell (.inl i) x=cells i x) ∧
    ∀ z, Reads Q (q 0) (.inr z) (code z)

theorem Stored.original (h : Stored k j cells Q b s t code q) :
    Runs k j cells Q b s t (fun n => project (q n)) := by
  refine ⟨h.1.1,h.1.2.1,h.2.1,project_step h.1.2.2.2.1,project_step h.1.2.2.2.2.1,?_⟩
  intro n
  obtain ⟨f,w,hw⟩ := h.1.2.2.2.2.2 n
  exact ⟨f,w,project_step hw⟩

theorem Stored.projects (h : Stored k j cells Q b s t code q)
    (hp : Runs k j cells R c a g p) (n : Nat) : project (q n)=p n :=
  congrFun (h.original.unique hp).2.2.2.2 n

theorem Stored.unique (h : Stored k j cells Q b s t code q)
    (u : Stored k j cells R c a g code r) : Q=R ∧ b=c ∧ s=a ∧ t=g ∧ q=r := by
  obtain ⟨hr,_,_,_,_⟩ := h.original.unique u.original
  subst R
  obtain ⟨l⟩ := (compatible_iff _).mp h.1.compatible
  obtain ⟨C,he,hf⟩ := chart_of_frame l h.1.2.2.2.1.1
  have hd := h.1.fits.unique u.1.fits
  have he' : (q 0).e=(r 0).e := congrArg Description.e hd
  have hf' : (q 0).f=(r 0).f := congrArg Description.f hd
  have ec : (q 0).cell=(r 0).cell := by
    funext i x
    cases i with
    | inl z => exact (h.2.1 z x).trans (u.2.1 z x).symm
    | inr z =>
      have hq := h.2.2 z x
      have hu := u.2.2 z x
      rw [← he,← hf] at hq
      rw [← he',← hf',← he,← hf] at hu
      exact ((C.numeral _ _).mp hq).trans ((C.numeral _ _).mp hu).symm
  have hq := h.1
  rw [ec] at hq
  exact hq.unique u.1

theorem Stored.reads (h : Stored k j cells Q b s t code q) (n : Nat) (z : J) :
    Reads Q (q n) (.inr z) (code z) := by
  induction n with
  | zero => exact h.2.2 z
  | succ n ih =>
    obtain ⟨l⟩ := (compatible_iff _).mp h.1.compatible
    obtain ⟨_,_,hs⟩ := h.1.2.2.2.2.2 n
    obtain ⟨_,hr⟩ := rotation_of_frame l hs.1
    exact (read_step hr hs _ _).mp ih

/-- Separate two numeral readings by the signed literal embedding.
This needs no argument from the earlier signed function space. -/
theorem numeral_separates (C : NativeIncidencePlane.ChartMap Q) {a b : Nat} {x : X}
    (ha : NativeIncidencePlane.Numeral Q C.E C.F a x)
    (hb : NativeIncidencePlane.Numeral Q C.E C.F b x) : a=b :=
  Int.ofNat.inj (integer_injective C (a:=.ofNat a) (b:=.ofNat b) ha hb)

theorem Stored.read_iff (h : Stored k j cells Q b s t code q) (n : Nat) (z : J) (d : Nat) :
    Reads Q (q n) (.inr z) d ↔ d=code z := by
  constructor
  · intro hd
    obtain ⟨l⟩ := (compatible_iff _).mp h.1.compatible
    obtain ⟨_,_,hs⟩ := h.1.2.2.2.2.2 n
    obtain ⟨C,he,hf⟩ := chart_of_frame l hs.1
    have h₁ := hd (q n).e
    have h₂ := h.reads n z (q n).e
    rw [← he,← hf] at h₁ h₂
    exact numeral_separates C h₁ h₂
  · rintro rfl
    exact h.reads n z

theorem Stored.step_iff (h : Stored k j cells Q b s t code q)
    (hp : Runs k j cells Q b s t p) (n : Nat) (f : Bool) (w : X → X → X) :
    Step Q f (q n) w (q (n+1)) ↔ Step Q f (p n) w (p (n+1)) := by
  rw [← h.projects hp n,← h.projects hp (n+1)]
  obtain ⟨_,_,hs⟩ := h.1.2.2.2.2.2 n
  exact ⟨project_step,fun he => ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,hs.2.2.2.2⟩⟩

theorem Stored.later (h : Stored k j cells Q b s t code q) (n : Nat) (a g : Bool) :
    ∃ u v, Stored u v (project (q n)).cell Q b a g code (fun m => q (n+m)) ∧
      Recognizes u v ∧ Incidence u=Q ∧ Incidence v=Q := by
  obtain ⟨u,v,hp,hu,hk,hj⟩ := h.1.later n a g
  exact ⟨u,v,⟨hp,fun _ _ => rfl,h.reads n⟩,hu,hk,hj⟩

theorem store (h : Runs k j cells Q b s t p) (code : J → Nat) :
    ∃ q, Stored k j cells Q b s t code q ∧
      (∀ n, project (q n)=p n ∧ ∀ z, Reads Q (q n) (.inr z) (code z)) ∧
      ∀ r, Stored k j cells Q b s t code r → r=q := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
  obtain ⟨C,he,hf⟩ := chart_of_frame l h.2.2.2.1.1
  let d : I ⊕ J → X → X :=
    Sum.elim cells (fun z _ => C.axisPoint (code z : NativeCompletedScalarAlgebra.Scalar))
  obtain ⟨a,g,q,hu,_⟩ := (recognition_solution k j d).mp h.observed.1
  have hd := h.fits.unique hu.fits
  have he' : (p 0).e=(q 0).e := congrArg Description.e hd
  have hf' : (p 0).f=(q 0).f := congrArg Description.f hd
  have hq : Runs k j d Q b s t q := by
    have ha : s=a := congrArg Description.firstSign hd
    have hg : t=g := congrArg Description.nextSign hd
    have hr : Q=Incidence k := congrArg Description.relation hd
    have hb : b=NativeIncidenceClaims.fullBits := congrArg Description.report hd
    rw [hr,hb,ha,hg]
    exact hu
  have h₀ : Stored k j cells Q b s t code q := by
    refine ⟨?_,fun i => hq.2.2.1 (.inl i),?_⟩
    · rw [show (q 0).cell=d from funext fun i => funext (hq.2.2.1 i)]
      exact hq
    · intro z x
      rw [hq.2.2.1,← he',← hf',← he,← hf]
      exact (C.numeral _ _).mpr rfl
  exact ⟨q,h₀,fun n => ⟨h₀.projects h n,h₀.reads n⟩,fun _ hr => (hr.unique h₀).2.2.2.2⟩

#print axioms numeral_separates
#print axioms Stored
#print axioms Stored.original
#print axioms Stored.unique
#print axioms Stored.read_iff
#print axioms Stored.step_iff
#print axioms Stored.later
#print axioms store
end Concise.NativeIncidenceDiagram.Replay
