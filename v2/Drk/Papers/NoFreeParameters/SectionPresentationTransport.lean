import Drk.Papers.NoFreeParameters.SymmetricCandidateStates
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Allowed finite section expansions and their transport in arbitrary dimension.

An expansion is constrained only by the section already carried by its input.
Moving its labels proves allowedness for the moved input. Every indexed section
of the existing complete `Packet` is retained. No equality with a successor is
built into allowedness, and no choice of successor is made in this module.

The final evaluation identity keeps the relation `G * U = U * F` explicit: it
calculates the consequence of that relation for finite section evaluation, not
its necessity for an unspecified abstract action. These are finite algebraic
presentations, not a theorem that every abstract presentation has this form.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.SectionPresentationTransport

open Matrix KernelJetCarrier KernelSectionTransport SymmetricCandidateStates

variable {n : ℕ}

/-- Every finite expansion of a carried section in the selected signed kernel. -/
-- Review role: SUPPORT | SectionPresentationTransport.Expansion
def Expansion (compact : Bool) (p : ℕ) (f : Section n) :=
  {c : Vec n →₀ ℂ // Finsupp.linearCombination ℂ (kernelSection compact p) c = f}

/-- Finite-presentability is precisely algebraic kernel-section span membership. -/
-- Review role: BRIDGE | SectionPresentationTransport.expansion_nonempty_iff
theorem expansion_nonempty_iff (compact : Bool) (p : ℕ) (f : Section n) :
    Nonempty (Expansion compact p f) ↔
      f ∈ Submodule.span ℂ (Set.range (kernelSection compact p)) := by
  constructor
  · rintro ⟨⟨c, hc⟩⟩
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, hc⟩
  · intro hf
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    exact ⟨⟨c, hc⟩⟩

/-- Expand all indexed content of the same whole packet. -/
-- Review role: SUPPORT | SectionPresentationTransport.Presentation
def Presentation (compact : Bool) (p : ℕ) {Index : Type*} (s : Packet n Index) :=
  (i : Index) → Expansion compact p (s.content i)

/-- No content slot is discarded in supplying a finite presentation. -/
-- Review role: BRIDGE | SectionPresentationTransport.presentation_nonempty_iff
theorem presentation_nonempty_iff (compact : Bool) (p : ℕ) {Index : Type*}
    (s : Packet n Index) :
    Nonempty (Presentation compact p s) ↔
      ∀ i, s.content i ∈ Submodule.span ℂ (Set.range (kernelSection compact p)) := by
  constructor
  · rintro ⟨e⟩ i
    exact (expansion_nonempty_iff compact p _).mp ⟨e i⟩
  · intro h
    exact ⟨fun i => Classical.choice ((expansion_nonempty_iff compact p _).mpr (h i))⟩

/-- Label transport is exactly pullback of the expanded section. -/
-- Review role: BRIDGE | SectionPresentationTransport.transported_expansion
theorem transported_expansion (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (f : Section n) (e : Expansion compact p f) :
    Finsupp.linearCombination ℂ (fun w => kernelSection compact p (U.mulVec w)) e.val =
      pullback U f := by
  have he : (fun w => kernelSection compact p (U.mulVec w)) =
      (fun w => pullback U (kernelSection compact p w)) := by
    funext w
    exact (pullback_section compact p U w).symm
  rw [he]
  exact ((pullback U).map_finsupp_linearCombination e.val).symm.trans
    (congrArg (pullback U) e.property)

/-- Allowedness is proved by the input expansion equation alone. -/
-- Review role: SUPPORT | SectionPresentationTransport.transportExpansion
def transportExpansion (compact : Bool) (p : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (f : Section n) (e : Expansion compact p f) : Expansion compact p (pullback U f) :=
  ⟨e.val.mapDomain U.mulVec, by
    rw [Finsupp.linearCombination_mapDomain]
    exact transported_expansion compact p U f e⟩

/-- Unitary reindexing keeps the coefficient of each moved label exactly;
distinct labels cannot merge under this transport. -/
-- Review role: BRIDGE | SectionPresentationTransport.transportExpansion_coefficient
theorem transportExpansion_coefficient (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (f : Section n) (e : Expansion compact p f) (w : Vec n) :
    (transportExpansion compact p U f e).val (U.mulVec w) = e.val w := by
  apply Finsupp.mapDomain_apply
  intro x y hxy
  have h := congrArg U.conjTranspose.mulVec hxy
  simpa only [mulVec_mulVec, hU, one_mulVec] using h

/-- Every input expansion is transported with the same full-packet action. -/
-- Review role: SUPPORT | SectionPresentationTransport.transportPresentation
def transportPresentation (compact : Bool) (p : ℕ) {Index : Type*}
    (U : Matrix (Fin n) (Fin n) ℂ) (s : Packet n Index)
    (e : Presentation compact p s) : Presentation compact p (transport U s) :=
  fun i => transportExpansion compact p U (s.content i) (e i)

/-- The existing signed-kernel test packet always admits finite presentations. -/
-- Review role: BRIDGE | SectionPresentationTransport.testPacket_presentable
theorem testPacket_presentable (compact : Bool) (Index : Type*) (δ : ℂ)
    (a : Fin n) (c : Index → ℂ) :
    Nonempty (Presentation compact (n + 1) (testPacket compact n Index δ a c)) := by
  apply (presentation_nonempty_iff compact (n + 1) _).mpr
  intro i
  exact Submodule.subset_span (Set.mem_range_self (c i • coordinateAnchor a))

/-- Pullbacks compose with the same matrix multiplication as label transport. -/
-- Review role: BRIDGE | SectionPresentationTransport.pullback_mul
theorem pullback_mul (U V : Matrix (Fin n) (Fin n) ℂ) (f : Section n) :
    pullback U (pullback V f) = pullback (U * V) f := by
  funext z
  simp only [pullback, LinearMap.coe_mk, AddHom.coe_mk,
    conjTranspose_mul, mulVec_mulVec]

/-- The adjoint undoes unitary pullback on the entire section, not only its label. -/
-- Review role: BRIDGE | SectionPresentationTransport.pullback_adjoint_inverse
theorem pullback_adjoint_inverse (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (f : Section n) :
    pullback U.conjTranspose (pullback U f) = f := by
  rw [pullback_mul, hU]
  funext z
  simp [pullback]

/-- Unitary label transport loses no coefficients, including when presentations
are nonunique as expansions of the same section. -/
-- Review role: BRIDGE | SectionPresentationTransport.transport_coefficients_inverse
theorem transport_coefficients_inverse (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (c : Vec n →₀ ℂ) :
    (c.mapDomain U.mulVec).mapDomain U.conjTranspose.mulVec = c := by
  rw [← Finsupp.mapDomain_comp]
  have hcomp : U.conjTranspose.mulVec ∘ U.mulVec = id := by
    funext w
    simp [mulVec_mulVec, hU]
  rw [hcomp, Finsupp.mapDomain_id]

/-- All expansions of the moved section arise from exactly one moved input
expansion. This is transport of allowed presentations, not uniqueness of an
expansion or an assumption on a successor. -/
-- Review role: BRIDGE | SectionPresentationTransport.expansionEquiv
def expansionEquiv (compact : Bool) (p : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (f : Section n) :
    Expansion compact p f ≃ Expansion compact p (pullback U f) where
  toFun := transportExpansion compact p U f
  invFun e := ⟨e.val.mapDomain U.conjTranspose.mulVec, by
    rw [Finsupp.linearCombination_mapDomain]
    exact (transported_expansion compact p U.conjTranspose (pullback U f) e).trans
      (pullback_adjoint_inverse U hU f)⟩
  left_inv e := by
    apply Subtype.ext
    exact transport_coefficients_inverse U hU e.val
  right_inv e := by
    apply Subtype.ext
    simpa only [transportExpansion, conjTranspose_conjTranspose] using
      transport_coefficients_inverse U.conjTranspose
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU) e.val

/-- Unitary transport is a bijection on all allowed presentations of the
complete packet, with the same action at every indexed content slot. -/
-- Review role: BRIDGE | SectionPresentationTransport.presentationEquiv
def presentationEquiv (compact : Bool) (p : ℕ) {Index : Type*}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (s : Packet n Index) :
    Presentation compact p s ≃ Presentation compact p (transport U s) :=
  Equiv.piCongrRight fun i => expansionEquiv compact p U hU (s.content i)

/-- Allowedness transport is reversible; this is stronger than nonemptiness
of the transported presentation family. -/
-- Review role: BRIDGE | SectionPresentationTransport.transportPresentation_bijective
theorem transportPresentation_bijective (compact : Bool) (p : ℕ) {Index : Type*}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (s : Packet n Index) :
    Function.Bijective (transportPresentation compact p U s) :=
  (presentationEquiv compact p U hU s).bijective

/-- A symmetry of the complete input reindexes its own allowed family.
The equality cast changes no coefficients or content slots. -/
-- Review role: BRIDGE | SectionPresentationTransport.fixedPresentationEquiv
def fixedPresentationEquiv (compact : Bool) (p : ℕ) {Index : Type*}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (s : Packet n Index) (hfix : transport U s = s) :
    Presentation compact p s ≃ Presentation compact p s :=
  (presentationEquiv compact p U hU s).trans
    (Equiv.cast (congrArg (Presentation compact p) hfix))

private theorem cast_presentation_val (compact : Bool) (p : ℕ) {Index : Type*}
    {s t : Packet n Index} (h : s = t) (e : Presentation compact p s) (i : Index) :
    ((Equiv.cast (congrArg (Presentation compact p) h)) e i).val = (e i).val := by
  subst t
  rfl

/-- Fixed-input allowedness preserves the entire finitely supported coefficient
packet, reindexed only at its geometric labels. -/
-- Review role: BRIDGE | SectionPresentationTransport.fixedPresentationEquiv_coefficients
theorem fixedPresentationEquiv_coefficients (compact : Bool) (p : ℕ) {Index : Type*}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (s : Packet n Index) (hfix : transport U s = s)
    (e : Presentation compact p s) (i : Index) :
    (fixedPresentationEquiv compact p U hU s hfix e i).val =
      (e i).val.mapDomain U.mulVec := by
  change ((Equiv.cast (congrArg (Presentation compact p) hfix))
    (presentationEquiv compact p U hU s e) i).val = _
  rw [cast_presentation_val compact p hfix]
  rfl

/-- The inverse within the same allowed family is exactly adjoint label
transport, not a new choice of expansion. -/
-- Review role: BRIDGE | SectionPresentationTransport.fixedPresentationEquiv_inverse_coefficients
theorem fixedPresentationEquiv_inverse_coefficients
    (compact : Bool) (p : ℕ) {Index : Type*}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (s : Packet n Index) (hfix : transport U s = s)
    (e : Presentation compact p s) (i : Index) :
    ((fixedPresentationEquiv compact p U hU s hfix).symm e i).val =
      (e i).val.mapDomain U.conjTranspose.mulVec := by
  let E := fixedPresentationEquiv compact p U hU s hfix
  have h := fixedPresentationEquiv_coefficients compact p U hU s hfix (E.symm e) i
  change (E (E.symm e) i).val = _ at h
  rw [E.apply_symm_apply] at h
  rw [h, transport_coefficients_inverse U hU]

/-- The anchor stabilizer acts reversibly on presentations of the SAME
symmetric packet in arbitrary dimension, for either signed kernel. -/
-- Review role: BRIDGE | SectionPresentationTransport.testPacketPresentationEquiv
def testPacketPresentationEquiv (compact : Bool) (Index : Type*) (δ : ℂ)
    (a : Fin n) (c : Index → ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (hfix : U.mulVec (coordinateAnchor a) = coordinateAnchor a) :
    Presentation compact (n + 1) (testPacket compact n Index δ a c) ≃
      Presentation compact (n + 1) (testPacket compact n Index δ a c) :=
  fixedPresentationEquiv compact (n + 1) U hU _
    (testPacket_stabilizer_fixed compact Index δ a c U hU hdet hfix)

/-- Evaluate an allowed expansion by the common finite label action. -/
-- Review role: SUPPORT | SectionPresentationTransport.evaluate
def evaluate (compact : Bool) (p : ℕ) (F : Matrix (Fin n) (Fin n) ℂ)
    (f : Section n) (e : Expansion compact p f) : Section n :=
  Finsupp.linearCombination ℂ (fun w => kernelSection compact p (F.mulVec w)) e.val

/-- Evaluation is independent of the expansion of the carried section. -/
-- Review role: BRIDGE | SectionPresentationTransport.evaluate_eq_pullback
theorem evaluate_eq_pullback (compact : Bool) (p : ℕ)
    (F : Matrix (Fin n) (Fin n) ℂ) (f : Section n) (e : Expansion compact p f) :
    evaluate compact p F f e = pullback F f :=
  transported_expansion compact p F f e

/-- The calculated intertwining of two represented actions gives exact
covariance for every allowed finite expansion, with no limit exchange. -/
-- Review role: BRIDGE | SectionPresentationTransport.evaluate_covariant
theorem evaluate_covariant (compact : Bool) (p : ℕ)
    (F G U : Matrix (Fin n) (Fin n) ℂ) (hconj : G * U = U * F)
    (f : Section n) (e : Expansion compact p f)
    (e' : Expansion compact p (pullback U f)) :
    evaluate compact p G (pullback U f) e' =
      pullback U (evaluate compact p F f e) := by
  simp only [evaluate_eq_pullback, pullback_mul, hconj]

/-- The same evaluation covariance applies to every indexed section of the
complete moved packet; no packet component is omitted. -/
-- Review role: BRIDGE | SectionPresentationTransport.presentation_evaluation_covariant
theorem presentation_evaluation_covariant (compact : Bool) (p : ℕ) {Index : Type*}
    (F G U : Matrix (Fin n) (Fin n) ℂ) (hconj : G * U = U * F)
    (s : Packet n Index) (e : Presentation compact p s)
    (e' : Presentation compact p (transport U s)) (i : Index) :
    evaluate compact p G ((transport U s).content i) (e' i) =
      pullback U (evaluate compact p F (s.content i) (e i)) :=
  evaluate_covariant compact p F G U hconj (s.content i) (e i) (e' i)

end Drk.FPL.SectionPresentationTransport
