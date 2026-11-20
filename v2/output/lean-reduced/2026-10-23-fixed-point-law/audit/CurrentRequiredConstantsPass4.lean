import Drk
import Lean.Util.FoldConsts
import Lean.DeclarationRange
open Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 0
partial def paperConstClosure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then paperConstClosure env rest seen
    else
      let seen := seen.insert n
      let localDecl := match env.getModuleIdxFor? n with
        | some idx => env.header.moduleNames[idx]!.toString.startsWith "Drk"
        | none => false
      if !localDecl then paperConstClosure env rest seen
      else match env.find? n with
        | none => paperConstClosure env rest seen
        | some ci => paperConstClosure env (ci.getUsedConstantsAsSet.toList ++ rest) seen
run_cmd do
  let env ← getEnv
  let roots : List Name := [`Drk.FPL.ConstructedCandidateExclusion.compact_four_family_certificate, `Drk.FPL.RealHomogeneousPowerReturn.admitted_empty, `Drk.FPL.RealHomogeneousPowerReturn.dimension_degree_admitted_empty, `Drk.FPL.QuaternionicCandidateRuleExclusion.no_transition, `Drk.FPL.OctonionicConvolutionReturn.compact_admitted_empty, `Drk.FPL.ActualGeneratedCarrier.pair_span_eq_top_of_actual_output, `Drk.FPL.CommutatorSelection.balanced_generator_eq_pairBlock, `Drk.FPL.ConstructedSelection.unit_trace_admission_iff_dimension_two, `Drk.FPL.SelectedGeneratorIdentification.selected_admitted_identification, `Drk.FPL.ConstructedUniqueness.exists_unique_history, `Drk.FPL.CompactReproductiveClosure.compact_recursive_closure, `Drk.FPL.CompactReproductiveClosure.compact_recursive_section_return, `Drk.FPL.KernelPhaseConnection.actual_coefficient_eq, `Drk.FPL.GeneratedSectionPresentations.value_eq_actual_output, `Drk.FPL.GeneratedSectionPresentations.presentations_realize, `Drk.FPL.GeneratedSectionPresentations.value_covariant, `Drk.FPL.ReproductiveSpecificationSymmetry.specification_iff_actual_output, `Drk.FPL.ReproductiveSpecificationSymmetry.recursive_specification, `Drk.FPL.ReproductiveSpecificationSymmetry.specification_iff_presentation_limit, `Drk.FPL.SuccessiveReturnEvaluation.actual_two_content, `Drk.FPL.SuccessiveReturnEvaluation.actual_four_successors, `Drk.FPL.ActualSuccessorCovariance.companion_unitary_covariance, `Drk.FPL.ActualSuccessorCovariance.sharedReturn_covariance, `Drk.FPL.ActualSuccessorCovariance.glued_successor_covariance, `Drk.FPL.CompactCubicSections.sectionSpace_finrank, `Drk.FPL.CompactCubicSections.kernel_sections_span_eq, `Drk.FPL.CompactReproductiveHilbert.carrier_reproducing, `Drk.FPL.CompactReproductiveHilbert.carrier_kernel_gram, `Drk.FPL.CompactReproductiveHilbert.successor_content_unitary, `Drk.FPL.CompactHomogeneousReturn.homogeneousKernel_return, `Drk.FPL.CompactHomogeneousReturn.homogeneous_section_transport, `Drk.FPL.CompactHomogeneousReturn.kernel_all_charts, `Drk.FPL.ProjectiveKernelTransport.kernel_covariance, `Drk.FPL.HamiltonianReturn.hamiltonian_isHermitian, `Drk.FPL.HamiltonianReturn.actual_exponential_formula, `Drk.FPL.HamiltonianReturn.actual_exponential_return, `Drk.FPL.HamiltonianReturn.actual_exponential_cycle, `Drk.FPL.HamiltonianReturn.actual_hamiltonian_regenerated]
  Lean.Elab.Command.liftIO <| IO.FS.writeFile "../audit/progress-pass4.txt" "starting closure\n"
  let used := paperConstClosure env roots {}
  Lean.Elab.Command.liftIO <| IO.println "Collected the referenced constants."
  Lean.Elab.Command.liftIO <| IO.FS.writeFile "../audit/required-names-pass4.json" (Json.pretty (toJson (used.toList.map Name.toString)))
  let mut rows : Array Json := #[]
  for n in used.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx]!
      if modName.toString.startsWith "Drk" then
        rows := rows.push <| Json.mkObj [("name", toJson n.toString),
          ("module", toJson modName.toString), ("required", toJson (used.contains n))]
  Lean.Elab.Command.liftIO <| IO.FS.writeFile "../audit/constant-dependencies-pass4.json" (Json.pretty (toJson rows))
