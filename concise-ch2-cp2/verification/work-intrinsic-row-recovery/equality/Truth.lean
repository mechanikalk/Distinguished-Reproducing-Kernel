namespace Concise.EqualityTest
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen Extraction
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- The two literal truth values already singled out by the historical tests. -/
def canonical (P : Prop) : Prop := P=False ∨ P=(¬False)

def positive (P : Prop) := profile P P = profile P (¬False)

def negative (P : Prop) := profile (¬P) P = profile (¬P) False

theorem yes {P : Prop} (p : P) (c : canonical P) : P=(¬False) :=
  c.resolve_left (fun eq => Eq.mp eq p)

theorem no {P : Prop} (p : ¬P) (c : canonical P) : P=False :=
  c.resolve_right (fun eq => p (Eq.mpr eq (fun h => h)))

theorem profile_yes (h : historical.{u,v,w}) {P : Prop} (p : P) (Q : Prop) :
    profile P Q = Q :=
  @h.1.2.1 Q (PLift P) ⟨⟨p⟩⟩

theorem profile_no (h : historical.{u,v,w}) {P : Prop} (p : ¬P) (Q : Prop) :
    profile P Q = (¬False) := by
  obtain ⟨n,sm,_,empty,_,_,vec,allB⟩ := h.1
  apply Eq.trans _ (boolean_one (two_exact.mp n) sm allB empty)
  apply Eq.trans _ (@allB (PLift P) (fun _ => false) []).symm
  exact quantified (small_ext vec) (fun i => (p i.down).elim)

theorem test (h : historical.{u,v,w}) (P R : Prop) :
    profile P R = profile P P ↔ (P → R=P) := by
  constructor
  · intro e p
    exact (profile_yes h p _).symm.trans (e.trans (profile_yes h p _))
  intro k
  rcases historical_em h P with p|p
  · exact congrArg (profile P) (k p)
  exact (profile_no h p _).trans (profile_no h p _).symm

theorem positive_iff (h : historical.{u,v,w}) (P : Prop) :
    positive P ↔ (P → P=(¬False)) := by
  exact ⟨fun eq p => ((test h P _).mp eq.symm p).symm,
    fun t => ((test h P _).mpr (fun p => (t p).symm)).symm⟩

theorem negative_iff (h : historical.{u,v,w}) (P : Prop) :
    negative P ↔ (¬P → P=False) := by
  constructor
  · intro e np
    exact (profile_yes h np _).symm.trans (e.trans (profile_yes h np _))
  intro k
  rcases historical_em h P with p|p
  · have nn : ¬¬P := fun no => no p
    exact (profile_no h nn _).trans (profile_no h nn _).symm
  exact congrArg (profile (¬P)) (k p)

theorem cases_exact (h : historical.{u,v,w}) (P : Prop) :
    canonical P ↔ positive P ∧ negative P := by
  apply Iff.trans _ (and_congr (positive_iff h P) (negative_iff h P)).symm
  exact ⟨fun c => ⟨fun p => yes p c,fun n => no n c⟩,
    fun t => (historical_em h P).elim (fun p => .inr (t.1 p)) (fun n => .inl (t.2 n))⟩

theorem equivalent {P Q : Prop} (c : canonical P) (d : canonical Q) (eq : P ↔ Q) :
    P=Q := by
  rcases c with x|x
  · exact x.trans (no (fun q => Eq.mp x (eq.mpr q)) d).symm
  exact x.trans (yes (eq.mp (Eq.mpr x (fun a => a))) d).symm

theorem reflects_here (h : historical.{u,v,w}) (P : Prop) :
    canonical P ↔ (¬¬P)=P := by
  have nn : canonical (¬¬P) := (double_decides h P).2.2
  exact ⟨fun c => equivalent nn c ⟨fun d => (historical_em h P).resolve_right d,fun p n => n p⟩,
    fun e => e ▸ nn⟩

theorem exact_profile (h : historical.{u,v,w}) :
    propEquality ↔ (∀ P, positive P) ∧ (∀ P, negative P) := by
  have all : propEquality ↔ ∀ P, canonical P :=
    ⟨fun pe P => (reflects_here h P).mpr (((residual h).2.mp ((residual h).1.mp pe)) P),
      fun c P Q eq => equivalent (c P) (c Q) eq⟩
  exact all.trans ⟨fun d => ⟨fun P => ((cases_exact h P).mp (d P)).1,
    fun P => ((cases_exact h P).mp (d P)).2⟩,
    fun t P => (cases_exact h P).mpr ⟨t.1 P,t.2 P⟩⟩

theorem literal_bits (h : historical.{u,v,w}) (P : Prop) :
    canonical P ↔ ∃ b : Bool, P=(b=true) := by
  obtain ⟨l,_⟩ := compression.mp h
  obtain ⟨n,sm,_,empty,_,_,_,allB⟩ := l
  have neg : negativeEquality.{0} := two_exact.mp n
  have tt := boolean_one neg sm allB empty
  have ft : (false=true)=False := neg (fun v => Bool.noConfusion v)
  constructor
  · rintro (x|x)
    · exact ⟨false,x.trans ft.symm⟩
    exact ⟨true,x.trans tt.symm⟩
  rintro ⟨b,e⟩
  cases b
  · exact .inl (e.trans ft)
  exact .inr (e.trans tt)

theorem binary (h : historical.{u,v,w}) {P Q : Prop} (p : canonical P) (q : canonical Q) :
    canonical (P ∧ Q) ∧ canonical (P ∨ Q) := by
  obtain ⟨_,_,_,_,_,pol,_⟩ := compression.mp h
  obtain ⟨a,ha⟩ := (literal_bits h P).mp p
  obtain ⟨b,hb⟩ := (literal_bits h Q).mp q
  exact ⟨(literal_bits h _).mpr ⟨a && b,(congrArg₂ And ha hb).trans (boolean_and pol a b)⟩,
    (literal_bits h _).mpr ⟨a || b,(congrArg₂ Or ha hb).trans (boolean_disj pol a b)⟩⟩

theorem lifted (h : historical.{u,v,w}) (P : Prop) {Q : Prop} (t : canonical Q) :
    canonical (profile P Q) := by
  rcases historical_em h P with p|p
  · exact (profile_yes h p Q).symm ▸ t
  exact .inr (profile_no h p Q)

theorem arrow (h : historical.{u,v,w}) (ex : extra) (P : Prop) {Q : Prop} (t : canonical Q) :
    canonical (P → Q) := by
  obtain ⟨l,_,_,_,_,_,_,_,_,_,_,_,_,_,fin,_⟩ := compression.mp h
  rcases historical_em h P with p|p
  · have e : (P → Q)=Q := @ex.1 Q P ⟨p⟩
    exact e.symm ▸ t
  exact .inr (empty_domain l ex fin p Q)

theorem finite_all (h : historical.{u,v,w}) (n : Nat) (p : Fin n → Prop)
    (t : ∀ i, canonical (p i)) : canonical (∀ i, p i) := by
  obtain ⟨l,_,_,_,_,_,_,_,_,_,_,_,_,_,fin,_⟩ := compression.mp h
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,_,_,vec,allB⟩ := l
    apply (literal_bits h _).mpr
    refine ⟨true,Eq.trans ?_ (@allB (Fin 0) (fun _ => false) []).symm⟩
    exact quantified (small_ext vec) (fun i => (Nat.not_lt_zero _ i.isLt).elim)
  | succ n ih =>
    have z := (binary h (t 0) (ih (fun i => p i.succ) (fun i => t i.succ))).1
    exact (@fin n p).symm ▸ z


theorem vectors (h : historical.{u,v,w}) {n : Nat} {T : Fin n → Type u}
    (f g : (i : Fin n) → T i) (c : ∀ i, canonical (f i=g i)) : canonical (f=g) := by
  obtain ⟨_,_,_,_,_,_,vec,_⟩ := h.1
  exact (@vec _ _ f g).symm ▸ finite_all h n _ c

/-- An interpretation respecting equivalence literally and fixing
    the two distinguished values. -/
def interpretation (R : Prop → Prop) :=
  R False=False ∧ R (¬False)=(¬False) ∧ ∀ P Q, (P ↔ Q) → R P=R Q

theorem normalized_unique (h : historical.{u,v,w}) (R : Prop → Prop) :
    interpretation R ↔ R = (fun P : Prop => ¬¬P) := by
  have ext : pointwise.{1,1} := small_ext h.1.2.2.2.2.2.2.1
  constructor
  · rintro ⟨zero,one,agree⟩
    apply ext
    intro P
    have t := double_decides h P
    rcases historical_em h P with p|p
    · have a : P ↔ ¬False := ⟨fun _ x => x,fun _ => p⟩
      exact (agree _ _ a).trans (one.trans (t.2.1.mpr (fun n => n p)).symm)
    have a : P ↔ False := ⟨p,False.elim⟩
    exact (agree _ _ a).trans (zero.trans (t.1.mpr p).symm)
  intro eq
  subst R
  refine ⟨(double_decides h False).1.mpr (fun t => t),
    (double_decides h (¬False)).2.1.mpr (fun t => t (fun x => x)),?_⟩
  intro P Q eq
  exact equivalent (double_decides h P).2.2 (double_decides h Q).2.2
    ⟨fun p nq => p (fun x => nq (eq.mp x)),fun q np => q (fun x => np (eq.mpr x))⟩

theorem fixed_inputs (h : historical.{u,v,w}) (R : Prop → Prop) (r : interpretation R) (P : Prop) :
    R P=P ↔ positive P ∧ negative P := by
  have e := (normalized_unique h R).mp r
  subst R
  exact (reflects_here h P).symm.trans (cases_exact h P)

theorem represented (h : historical.{u,v,w}) (R : Prop → Prop) (r : interpretation R)
    (P Q : Prop) : R P=R Q ↔ (P ↔ Q) := by
  refine ⟨?_,r.2.2 P Q⟩
  intro eq
  have e := (normalized_unique h R).mp r
  subst R
  exact ⟨fun p => (historical_em h Q).resolve_right (Eq.mp eq (fun n => n p)),
    fun q => (historical_em h P).resolve_right (Eq.mpr eq (fun n => n q))⟩

end Concise.EqualityTest
