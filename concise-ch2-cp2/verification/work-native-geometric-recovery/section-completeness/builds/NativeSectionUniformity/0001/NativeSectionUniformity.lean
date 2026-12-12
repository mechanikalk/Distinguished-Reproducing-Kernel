import NativeSectionCauchyPositive

/-! A separated rational uniform structure on the energy-Cauchy quotient of finite kernel sections.
Closeness is defined using witnesses representing the two classes, so it is
intrinsic to those classes. Changing representatives is controlled by a proved
constant-factor estimate. No metric value, limit or completeness is assumed. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCompleteness
open NativeHyperbolicSectionCarrier (Section)
open NativeSectionCauchy

/-- An eventual energy bound witnessed by representatives of the classes.
The numerical radius parametrizes the rational uniform neighborhoods. -/
def Close (x y : CompletedSection) (epsilon : Rat) : Prop :=
  ∃ a b : Sequence, ofSequence a=x ∧ ofSequence b=y ∧
    ∃ N : Nat, ∀ n : Nat, N ≤ n → energy (diff (a.values n) (b.values n)) < epsilon

def ClassCauchy (f : Nat → CompletedSection) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ m n : Nat, N ≤ m → N ≤ n → Close (f m) (f n) epsilon

def Converges (f : Nat → CompletedSection) (x : CompletedSection) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ n : Nat, N ≤ n → Close (f n) x epsilon

theorem energy_chain (a b c d : Section) :
    energy (diff a d) ≤ 2*energy (diff a b)+4*energy (diff b c)+4*energy (diff c d) := by
  have h := energy_triangle a b d
  have k := energy_triangle b c d
  grind

theorem close_of_representatives (a b : Sequence) (epsilon : Rat)
    (h : ∃ N : Nat, ∀ n : Nat, N ≤ n → energy (diff (a.values n) (b.values n)) < epsilon) :
    Close (ofSequence a) (ofSequence b) epsilon := ⟨a,b,rfl,rfl,h⟩

theorem close_refl (x : CompletedSection) (epsilon : Rat) (he : 0 < epsilon) : Close x x epsilon := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  refine ⟨a,a,ha,ha,0,fun n _ => ?_⟩
  rw [diff_self,energy_zero]
  exact he

theorem close_symm {x y : CompletedSection} {epsilon : Rat} (h : Close x y epsilon) : Close y x epsilon := by
  obtain ⟨a,b,ha,hb,N,hN⟩ := h
  refine ⟨b,a,hb,ha,N,fun n hn => ?_⟩
  rw [energy_reverse]
  exact hN n hn

theorem close_mono {x y : CompletedSection} {epsilon eta : Rat}
    (h : Close x y epsilon) (he : epsilon ≤ eta) : Close x y eta := by
  obtain ⟨a,b,ha,hb,N,hN⟩ := h
  refine ⟨a,b,ha,hb,N,fun n hn => ?_⟩
  have ht := hN n hn
  grind only

/-- Transport any witness to fixed representatives, with controlled tolerance. -/
theorem close_representatives {a b : Sequence} {epsilon : Rat} (he : 0 < epsilon)
    (h : Close (ofSequence a) (ofSequence b) epsilon) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → energy (diff (a.values n) (b.values n)) < 10*epsilon := by
  obtain ⟨c,d,hc,hd,N,hN⟩ := h
  have hac := (ofSequence_eq_iff a c).mp hc.symm
  have hdb := (ofSequence_eq_iff d b).mp hd
  obtain ⟨M,hM⟩ := hac epsilon he
  obtain ⟨L,hL⟩ := hdb epsilon he
  refine ⟨N+M+L,fun n hn => ?_⟩
  have h1 := hM n (by omega)
  have h2 := hN n (by omega)
  have h3 := hL n (by omega)
  have ht := energy_chain (a.values n) (c.values n) (d.values n) (b.values n)
  grind

/-- The intermediate class may have two distinct representatives. -/
theorem close_triangle {x y z : CompletedSection} {epsilon : Rat} (he : 0 < epsilon)
    (hxy : Close x y epsilon) (hyz : Close y z epsilon) : Close x z (10*epsilon) := by
  obtain ⟨a,b,ha,hb,N,hN⟩ := hxy
  obtain ⟨c,d,hc,hd,M,hM⟩ := hyz
  have hbc := (ofSequence_eq_iff b c).mp (hb.trans hc.symm)
  obtain ⟨L,hL⟩ := hbc epsilon he
  refine ⟨a,d,ha,hd,N+M+L,fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hL n (by omega)
  have h3 := hM n (by omega)
  have ht := energy_chain (a.values n) (b.values n) (c.values n) (d.values n)
  grind

theorem close_chain_three {w x y z : CompletedSection} {epsilon : Rat} (he : 0 < epsilon)
    (hwx : Close w x epsilon) (hxy : Close x y epsilon) (hyz : Close y z epsilon) :
    Close w z (100*epsilon) := by
  have h := close_triangle he hwx hxy
  have h' := close_mono hyz (show epsilon ≤ 10*epsilon by grind)
  have h'' := close_triangle (show 0 < 10*epsilon by grind) h h'
  have hrad : 10*(10*epsilon)=100*epsilon := by grind
  rwa [hrad] at h''

theorem close_constants_bound {a b : Section} {epsilon : Rat} (he : 0 < epsilon)
    (h : Close (embed a) (embed b) epsilon) : energy (diff a b) < 10*epsilon := by
  obtain ⟨N,hN⟩ := close_representatives (a := sequenceConstant a) (b := sequenceConstant b) he h
  exact hN N (Nat.le_refl N)

/-- The rational uniform structure separates distinct quotient classes. -/
theorem separated (x y : CompletedSection)
    (h : ∀ epsilon : Rat, 0 < epsilon → Close x y epsilon) : x=y := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  obtain ⟨b,hb⟩ := Quotient.exists_rep y
  have hab : Equivalent a.values b.values := by
    intro epsilon he
    have hd : 0 < epsilon/12 := by grind
    have hh := h (epsilon/12) hd
    rw [← ha,← hb] at hh
    obtain ⟨N,hN⟩ := close_representatives hd hh
    refine ⟨N,fun n hn => ?_⟩
    have ht := hN n hn
    grind
  exact ha.symm.trans (((ofSequence_eq_iff a b).mpr hab).trans hb)

theorem embedding_dense (x : CompletedSection) (epsilon : Rat) (he : 0 < epsilon) :
    ∃ a : Section, Close (embed a) x epsilon := by
  obtain ⟨f,hf⟩ := Quotient.exists_rep x
  obtain ⟨N,hN⟩ := f.cauchy epsilon he
  refine ⟨f.values N,sequenceConstant (f.values N),f,rfl,hf,N,fun n hn => ?_⟩
  exact hN N n (Nat.le_refl N) hn

/-- The original energy-Cauchy representative converges to its quotient class. -/
theorem representative_converges (a : Sequence) : Converges (fun n => embed (a.values n)) (ofSequence a) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := a.cauchy epsilon he
  refine ⟨N,fun n hn => ?_⟩
  exact ⟨sequenceConstant (a.values n),a,rfl,rfl,N,fun m hm => hN n m hn hm⟩

theorem limit_unique {f : Nat → CompletedSection} {x y : CompletedSection}
    (hx : Converges f x) (hy : Converges f y) : x=y := by
  apply separated
  intro epsilon he
  have hd : 0 < epsilon/12 := by grind
  obtain ⟨N,hN⟩ := hx (epsilon/12) hd
  obtain ⟨M,hM⟩ := hy (epsilon/12) hd
  have ht := close_triangle hd (close_symm (hN (N+M) (by omega))) (hM (N+M) (by omega))
  exact close_mono ht (by grind)

end Concise.NativeSectionCompleteness
