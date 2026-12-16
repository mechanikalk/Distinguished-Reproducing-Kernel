import ReturnLimitBase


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Search a finite prefix. A hit furnishes the first such index in
    the whole sequence, even when the sequence has repetitions. -/
theorem lim_logic_search (P : Nat → Prop) (dec : ∀ n, P n ∨ ¬ P n) (k : Nat) :
    (∀ n, n < k → ¬ P n) ∨ ∃ n, n < k ∧ P n ∧ ∀ i, P i → n ≤ i := by
  induction k with
  | zero => exact .inl (fun n hn => False.elim (Nat.not_lt_zero n hn))
  | succ k ih =>
    rcases ih with no|⟨n,nk,pn,first⟩
    · rcases dec k with yes|bad
      · exact .inr ⟨k,Nat.lt_succ_self k,yes,fun i pi =>
          (Nat.lt_or_ge i k).resolve_left (fun lt => no i lt pi)⟩
      refine .inl ?_
      intro n hn pn
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with eq|lt
      · exact bad (eq ▸ pn)
      exact no n lt pn
    exact .inr ⟨n,Nat.lt_succ_of_lt nk,pn,first⟩

/-- For a generated value, test whether P has occurred by its first
    appearance. One listing index bounds both finite searches. -/
theorem lim_logic_test (h : rf_law Q e o) (s : Start Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D)
    (P : Nat → Prop) (dec : ∀ n, P n ∨ ¬ P n) (cz : cb_constructible Q e f o z) :
    (∀ m, D m z → ∃ i, i ≤ m ∧ P i) ∨ ¬ (∀ m, D m z → ∃ i, i ≤ m ∧ P i) := by
  have fz := cb_real s cz
  have listed (m : Nat) : D m z ∨ ¬ D m z := by
    obtain ⟨w,dw,only⟩ := d.1 m
    have fw := cb_real s (d.2.1 m w dw)
    rcases lub_cases h s fz fw with lt|wz
    · exact .inr (fun dz => lt.2 (only z dz))
    rcases lub_cases h s fw fz with lt|zw
    · exact .inr (fun dz => lt.2 (only z dz).symm)
    exact .inl (norm_antisymm s.1.spine wz zw ▸ dw)
  obtain ⟨k,dk⟩ := d.2.2 z cz
  rcases lim_logic_search (fun n => D n z) listed (k+1) with no|⟨n,_,dn,first⟩
  · exact False.elim (no k (Nat.lt_succ_self k) dk)
  rcases lim_logic_search P dec (n+1) with none|⟨i,hi,pi,_⟩
  · exact .inr (fun ok => (ok n dn).elim fun i hit =>
      none i (Nat.lt_succ_of_le hit.1) hit.2)
  exact .inl (fun m dm => ⟨i,Nat.le_trans (Nat.le_of_lt_succ hi) (first m dm),pi⟩)

/-- A positive lower bound for all positive entries in any given finite
    prefix, also bounded by the unit. The empty prefix starts at the unit. -/
theorem lim_logic_floor (h : rf_law Q e o) (s : Start Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D) (n : Nat) :
    ∃ b, Adjoint Q e f b b ∧ NormLess Q e o b ∧ NormBelow Q e f b e ∧
      ∀ m, m < n → ∀ z, D m z → NormLess Q e o z → NormBelow Q e f b z := by
  have p := s.1.spine
  induction n with
  | zero =>
    exact ⟨e,adjoint_unit p,lub_unit_positive s,norm_refl p (.inl rfl),
      fun m hm => False.elim (Nat.not_lt_zero m hm)⟩
  | succ n ih =>
    obtain ⟨b,fb,ob,be,prev⟩ := ih
    obtain ⟨w,dw,only⟩ := d.1 n
    have fw := cb_real s (d.2.1 n w dw)
    have next : ∃ a, Adjoint Q e f a a ∧ NormLess Q e o a ∧ NormBelow Q e f a b ∧
        (NormLess Q e o w → NormBelow Q e f a w) := by
      rcases lub_cases h s (adjoint_zero p) fw with ow|wo
      · rcases lub_total h s fw fb with wb|bw
        · exact ⟨w,fw,ow,wb,fun _ => norm_refl p fw.1⟩
        exact ⟨b,fb,ob,norm_refl p fb.1,fun _ => bw⟩
      exact ⟨b,fb,ob,norm_refl p fb.1,fun ow => False.elim (lub_absurd s ow wo)⟩
    obtain ⟨a,fa,oa,ab,aw⟩ := next
    refine ⟨a,fa,oa,norm_trans p s.from_contact ab be,?_⟩
    intro m hm z dz oz
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with eq|lt
    · obtain rfl := eq
      obtain rfl := only z dz
      exact aw oz
    exact norm_trans p s.from_contact ab (prev m lt z dz oz)

/-- Include the nonpositive generated values and admit each positive
    generated value up to the unit only if P has appeared by its first
    listing. A hit of P admits every generated point sufficiently close
    to zero from above. Density rules out zero as an upper bound then. -/
theorem lim_logic (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D) : lim_wlpo := by
  intro P dec
  have p := s.1.spine
  have fo := adjoint_zero p
  let U := fun z => cb_constructible Q e f o z ∧ NormBelow Q e f z e ∧
    (NormBelow Q e f z o ∨ ∀ m, D m z → ∃ i, i ≤ m ∧ P i)
  have pop : U o := ⟨cb_zero,lub_le s (lub_unit_positive s),.inl (norm_refl p fo.1)⟩
  have decide : ∀ z, cb_constructible Q e f o z → U z ∨ ¬ U z := by
    intro z cz
    have fz := cb_real s cz
    rcases lub_decide_le h s fz (adjoint_unit p) with ze|no
    · rcases lub_decide_le h s fz fo with zo|pos
      · exact .inl ⟨cz,ze,.inl zo⟩
      rcases lim_logic_test h s d P dec cz with yes|bad
      · exact .inl ⟨cz,ze,.inr yes⟩
      exact .inr (fun uz => bad (uz.2.2.resolve_left pos))
    exact .inr (fun uz => no uz.2.1)
  obtain ⟨a,up,least⟩ := c U (fun _ uz => uz.1) decide ⟨o,pop⟩
    ⟨e,adjoint_unit p,fun _ uz => uz.2.1⟩
  rcases lub_cases h s fo up.1 with oa|ao
  · refine .inr ?_
    intro no
    apply lub_absurd s oa
    refine least o ⟨fo,?_⟩
    rintro z ⟨cz,_,zo|hit⟩
    · exact zo
    obtain ⟨m,dm⟩ := d.2.2 z cz
    obtain ⟨i,_,pi⟩ := hit m dm
    exact False.elim (no i pi)
  refine .inl ?_
  intro n pn
  obtain ⟨b,fb,ob,be,prev⟩ := lim_logic_floor h s d n
  apply lub_decided_dense h s c fo fb ob
  intro z cz oz zb
  have ze := norm_trans p s.from_contact (lub_le s zb) be
  have hit (m : Nat) (dm : D m z) : ∃ i, i ≤ m ∧ P i :=
    ⟨n,(Nat.lt_or_ge m n).resolve_left (fun lt => lub_absurd s zb (prev m lt z dm oz)),pn⟩
  exact lub_absurd s oz (norm_trans p s.from_contact (up.2 z ⟨cz,ze,.inr hit⟩) ao)

#print axioms lim_logic_search
#print axioms lim_logic_test
#print axioms lim_logic_floor
#print axioms lim_logic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
