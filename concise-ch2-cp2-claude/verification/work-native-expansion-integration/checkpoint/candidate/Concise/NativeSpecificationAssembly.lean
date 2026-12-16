import Concise.NativeExpansionMeaning
import Concise.NativeCompanionMeaning
import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry

/-! Assemble the complete source relation from the two arbitrarily checked
clauses. One companion and one output are shared by every conjunct. This is
an assembly theorem, not yet a numeric encoding of the joint Specification. -/
noncomputable section
namespace Concise.NativeSpecificationAssembly
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.CarriedAnchorFrame Drk.FPL.GeneratedSectionPresentations
open Drk.FPL.CommutatorSelection
open Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport
open Drk.FPL.ReproductiveSpecificationSymmetry

theorem pullback_mem (compact : Bool) (h : NativeExpansionMeaning.FullStatement compact)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (f : sectionSpan compact) :
    pullback U (f : Section) ∈ sectionSpan compact := by
  obtain ⟨p⟩ := expansion_nonempty compact f
  rw [← h U f p, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro w _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨U.mulVec w, rfl⟩

def transportedSection (compact : Bool) (h : NativeExpansionMeaning.FullStatement compact)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (f : sectionSpan compact) : sectionSpan compact :=
  ⟨pullback U f, pullback_mem compact h U f⟩

def output {compact : Bool} {Index : Type*}
    (h : NativeExpansionMeaning.FullStatement compact) (s : State compact Index) (μ : Vec) :
    Kernel × State compact Index :=
  let Q := tangentGenerator s.direction μ
  let K := fun z w => s.kernelIn (Q.mulVec z) (Q.mulVec w)
  (K, {
    kernelIn := K
    phase := s.phase
    direction := Q.mulVec s.direction
    content := fun i => transportedSection compact h Q (s.content i)})

theorem output_satisfies {compact : Bool} {Index : Type*}
    (h : NativeExpansionMeaning.FullStatement compact) (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (μ : Vec)
    (hμ : NativeCompanionMeaning.CompanionRelation s.phase s.direction μ) :
    Specification s (output h s μ) := by
  refine ⟨hs, μ, hμ.1, hμ.2, rfl, rfl, rfl, rfl, ?_⟩
  intro i p
  exact (h (tangentGenerator s.direction μ) (s.content i) p).symm

theorem state_ext {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hd : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hd
  cases hc
  rfl

theorem unique_output (h : NativeCompanionMeaning.FullStatement)
    {compact : Bool} {Index : Type*} {s : State compact Index} {x y : Kernel × State compact Index}
    (hx : Specification s x) (hy : Specification s y) : x = y := by
  rcases hx with ⟨hs, μ, ho, hdet, hk, hi, hp, hd, hc⟩
  rcases hy with ⟨_, ν, ho', hdet', hk', hi', hp', hd', hc'⟩
  obtain ⟨w, _, hw⟩ := h s.phase s.direction hs.2.2
  have hm := hw μ ⟨ho, hdet⟩
  have hn := hw ν ⟨ho', hdet'⟩
  rw [hm] at hk hd hc
  rw [hn] at hk' hd' hc'
  apply Prod.ext (hk.trans hk'.symm)
  apply state_ext (hi.trans ((hk.trans hk'.symm).trans hi'.symm))
    (hp.trans hp'.symm) (hd.trans hd'.symm)
  funext i
  apply Subtype.ext
  obtain ⟨p⟩ := expansion_nonempty compact (s.content i)
  exact (hc i p).trans (hc' i p).symm

theorem exists_unique (hc : NativeCompanionMeaning.FullStatement)
    {compact : Bool} (he : NativeExpansionMeaning.FullStatement compact)
    {Index : Type*} (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    ∃! y, Specification s y := by
  obtain ⟨μ, hμ, _⟩ := hc s.phase s.direction hs.2.2
  have hout := output_satisfies he s hs μ hμ
  exact ⟨output he s μ, hout, fun _ hy => unique_output hc hy hout⟩

theorem exists_unique_of_accepted (c : NativeUniquePairCore.Certificate)
    (hc : NativeUniquePairCore.check c NativeCompanionCore.problem = true)
    (compact : Bool) (p : NativeEqualityCore.Proof)
    (hp : NativeFiniteSumCore.check p (NativeExpansionCore.problem compact) = true)
    {Index : Type*} (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    ∃! y, Specification s y :=
  exists_unique (NativeCompanionMeaning.full_of_accepted c hc)
    (NativeExpansionMeaning.full_of_accepted compact p hp) s hs

end Concise.NativeSpecificationAssembly
