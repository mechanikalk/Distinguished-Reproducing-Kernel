import NativePositiveSolution
import Lean

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import"
  let cohort : List Name := [
    `NativePositiveBits,
    `NativePositiveCanonical,
    `NativePositiveCompile,
    `NativePositiveControl,
    `NativePositiveDecision,
    `NativePositiveFiniteAxis,
    `NativePositiveFiniteBounds,
    `NativePositiveFiniteClosure,
    `NativePositiveFiniteGaussian,
    `NativePositiveFiniteGram,
    `NativePositiveFiniteLabels,
    `NativePositiveFiniteLiteral,
    `NativePositiveFiniteNorm,
    `NativePositiveFinitePlane,
    `NativePositiveFiniteRatio,
    `NativePositiveFiniteReal,
    `NativePositiveFixed,
    `NativePositiveFold,
    `NativePositiveGate,
    `NativePositiveGram,
    `NativePositiveGramLinearity,
    `NativePositiveInfinite,
    `NativePositiveInfiniteControl,
    `NativePositiveLogic,
    `NativePositiveMetric,
    `NativePositiveNull,
    `NativePositivePressure,
    `NativePositivePrinciples,
    `NativePositiveReflection,
    `NativePositiveRows,
    `NativePositiveRules,
    `NativePositiveSaturate,
    `NativePositiveSolution,
    `NativePositiveSyntax,
    `NativePositiveTable,
    `NativePositiveTriple,
    `NativePositiveUnion]
  let pureNames : List Name := [
    `Concise.NativeIncidenceDiagram.PositiveRatio,
    `Concise.NativeIncidenceDiagram.NonnegRatio,
    `Concise.NativeIncidenceDiagram.FiniteGaussian,
    `Concise.NativeIncidenceDiagram.FiniteReal,
    `Concise.NativeIncidenceDiagram.DrawnPoint,
    `Concise.NativeIncidenceDiagram.RowPoint,
    `Concise.NativeIncidenceDiagram.RowPoint.MetricLaws,
    `Concise.NativeIncidenceDiagram.SignedMetricLaws,
    `Concise.NativeIncidenceDiagram.RowPoint.FiniteDrawing,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure,
    `Concise.NativeIncidenceDiagram.LocalBook.TripleDefinite,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula,
    `Concise.NativeIncidenceDiagram.LocalBook.Idempotent,
    `Concise.NativeIncidenceDiagram.LocalBook.Stroke,
    `Concise.NativeIncidenceDiagram.LocalBook.Pins,
    `Concise.NativeIncidenceDiagram.LocalBook.Forced,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.Draw,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.consequence,
    `Concise.NativeIncidenceDiagram.LocalBook.Provable,
    `Concise.NativeIncidenceDiagram.LocalBook.SequentRule,
    `Concise.NativeIncidenceDiagram.LocalBook.RuleLaws,
    `Concise.NativeIncidenceDiagram.LocalBook.OnPoints,
    `Concise.NativeIncidenceDiagram.LocalBook.Certificate,
    `Concise.NativeIncidenceDiagram.LocalBook.Level,
    `Concise.NativeIncidenceDiagram.LocalBook.levels,
    `Concise.NativeIncidenceDiagram.LocalBook.unionMeaning,
    `Concise.NativeIncidenceDiagram.LocalBook.Listed,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation,
    `Concise.NativeIncidenceDiagram.LocalBook.PropEquality,
    `Concise.NativeIncidenceDiagram.LocalBook.RelatedQuotients,
    `Concise.NativeIncidenceDiagram.LocalBook.ChoiceWitness]
  let forbidden := ["Concise.NativeCauchy","Concise.NativeGaussianRational",
    "Concise.NativeCompleted","Concise.NativeSelection.","Concise.NativeRelationSelection.",
    "Concise.NativeIncidencePlane.ChartMap","Concise.NativeIncidenceDiagram.Realizable",
    "Concise.NativeIncidenceDiagram.AxisData","Concise.NativeIncidenceDiagram.AxisLimits",
    "Concise.NativeIncidenceDiagram.Named","Concise.NativeIncidenceDiagram.GaussianCode.value",
    "Concise.NativeIncidenceDiagram.GaussianTerm.Value","Concise.NativeIncidenceDiagram.Written",
    "Concise.NativeIncidenceDiagram.GaussianCode.Eval","Concise.NativeIncidenceDiagram.GaussianCode.Near",
    "Concise.NativeIncidenceDiagram.GaussianCode.Positive","Concise.NativeIncidenceDiagram.IntegerTerm.value",
    "Concise.NativeIncidenceDiagram.Calibrates","Concise.NativeIncidenceDiagram.SignedVolume",
    "Concise.NativeIncidenceDiagram.Recognizes","Concise.NativeIncidenceDiagram.RapidTests",
    "Concise.NativeIncidenceDiagram.Chart","Concise.NativeIncidenceClaims.theory",
    "Concise.NativeDirectUpdate.Fixed","Concise.NativeIncidenceDiagram.Journal.meaning",
    "Concise.NativeIncidenceDiagram.TransferBook.meaning", "Concise.NativeIncidenceDiagram.MarkedChart",
    "Concise.NativeIncidenceDiagram.TransferBook.Joint","Concise.NativeIncidenceDiagram.TransferBook.Linked",
    "Rat.", "Classical.choice", "Quot.sound", "propext"]
  let axiomFree : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signal_inj,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.bit_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.bit_and,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.bit_or,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.bit_not,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_laws_iff_total,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.metric_iff_rows_stable,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_flip,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_both,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_imply,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_wires,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_instruction,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_manual,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_question,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_consequence,
    `Concise.NativeIncidenceDiagram.LocalBook.proof_iff_check,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_check,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_entails,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.countermodel,
    `Concise.NativeIncidenceDiagram.LocalBook.without_head,
    `Concise.NativeIncidenceDiagram.LocalBook.extended_single_head,
    `Concise.NativeIncidenceDiagram.LocalBook.erase_exact,
    `Concise.NativeIncidenceDiagram.LocalBook.missing_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.missing_model,
    `Concise.NativeIncidenceDiagram.LocalBook.missing_rejects,
    `Concise.NativeIncidenceDiagram.LocalBook.extended_dark,
    `Concise.NativeIncidenceDiagram.LocalBook.extended_only_sixteen,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.nontrivial,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.manual_control,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.rule_control,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.rule_independent,
    `Concise.NativeIncidenceDiagram.LocalBook.split_of_principles,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.split_of_representations,
    `Concise.NativeIncidenceDiagram.numeral_radial,
    `Concise.NativeIncidenceDiagram.PositiveMark.axis,
    `Concise.NativeIncidenceDiagram.PositiveMark.literal,
    `Concise.NativeIncidenceDiagram.PositiveMark.step,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.positive_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mark_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mark_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mark_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mark_conj,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ratio_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ratio_nonzero,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_one,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.nonneg_divide,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gram_scaled,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gram_deficit,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gram_energy,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_bounds,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.strict_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_bounds,
    `Concise.NativeIncidenceDiagram.Drawn.sum,
    `Concise.NativeIncidenceDiagram.Drawn.product,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_star,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_difference,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_division,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_form,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_residual,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_real,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_imag,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_scale,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_turn,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_conj,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_inv,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_gaussian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_quadrance_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_row_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_drawn,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_iff_gaussian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_trace,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_iff_fixed_drawing,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_cases,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_fixed,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_opp,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_step,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.signed_square,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.imag_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.imag_term,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_plus_skew,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.imag_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_labels,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_norm_nonnegative,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.nonneg_vanish,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_positive,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.clear_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.clear_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ratio_axis,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ratio_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.ratio_product,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.positive_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.nonneg_sum,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_conj,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_add,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_mul,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_neg,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_inv,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_square,
    `Concise.NativeIncidenceDiagram.LocalBook.listed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.union_inhabited,
    `Concise.NativeIncidenceDiagram.LocalBook.geometric_fixed_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.solution_projects,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.geometry,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.finite_recovery,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.rule_recovery,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.unique_values,
    `Concise.NativeIncidenceDiagram.LocalBook.Level.previous,
    `Concise.NativeIncidenceDiagram.LocalBook.Level.new_claim,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.interpret,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.equation,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.justified,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.extension_rule,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.project,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.next,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.exact_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.single_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Adequate.new_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.adequate,
    `Concise.NativeIncidenceDiagram.LocalBook.folded_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.solution_unchanged,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.fold_back,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.keep,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.idempotent_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.pins_signal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gate,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.read_matching,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.encode_pins,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.draw_signal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gate_output,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.draw_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.refute_or_prove,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gram_ratios,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gram_residual_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gram_projected_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_of_quadrance_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.quadrance_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.metric_iff_clean_stable,
    `Concise.NativeIncidenceDiagram.PencilMoves.gram_axis,
    `Concise.NativeIncidenceDiagram.PencilMoves.gram_add,
    `Concise.NativeIncidenceDiagram.PencilMoves.gram_multiple,
    `Concise.NativeIncidenceDiagram.PencilMoves.gram_scale,
    `Concise.NativeIncidenceDiagram.PencilMoves.gram_residual,
    `Concise.NativeIncidenceDiagram.LocalBook.listed_proper,
    `Concise.NativeIncidenceDiagram.LocalBook.listed_cover,
    `Concise.NativeIncidenceDiagram.LocalBook.listed_nonempty,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.first,
    `Concise.NativeIncidenceDiagram.LocalBook.infinite_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.infinite_nonempty_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.unique_infinite,
    `Concise.NativeIncidenceDiagram.LocalBook.constant_equation,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.represented,
    `Concise.NativeIncidenceDiagram.LocalBook.constant_nonempty,
    `Concise.NativeIncidenceDiagram.LocalBook.equation_does_not_force,
    `Concise.NativeIncidenceDiagram.LocalBook.support_reflection_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.listed_single_head,
    `Concise.NativeIncidenceDiagram.LocalBook.listed_erasure,
    `Concise.NativeIncidenceDiagram.LocalBook.listed_independent,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.listed_countermodel,
    `Concise.NativeIncidenceDiagram.LocalBook.Conflict.sound,
    `Concise.NativeIncidenceDiagram.LocalBook.Conflict.assigned,
    `Concise.NativeIncidenceDiagram.LocalBook.Conflict.resolve,
    `Concise.NativeIncidenceDiagram.LocalBook.proof_or_counterexample,
    `Concise.NativeIncidenceDiagram.LocalBook.proof_iff,
    `Concise.NativeIncidenceDiagram.SignedMetricLaws.complete,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.reverse_denominator,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.reverse_metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.negative_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mixed_metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.spread_unit,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gram_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.zero_diagonal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.zero_of_agreement,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.zero_of_row,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.stable_of_metric,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.radial_iff_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.definite_of_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.compact_zero_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.compact_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_loop_of_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.compact_of_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_loop_iff_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.norm_pairing,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.two_norm_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.norm_ratio,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.three_norm_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.no_box,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.moves,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.reflection,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.projection,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.limits,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.separation,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.point,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.step,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.sparse,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.twenty,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.valid,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.three,
    `Concise.NativeIncidenceDiagram.LocalBook.pressure_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.ChoiceWitness.use_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.propositional_instances,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.address_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.representation_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.principles_at,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.principles_somewhere,
    `Concise.NativeIncidenceDiagram.LocalBook.InfiniteEquation.not_all_represented,
    `Concise.NativeIncidenceDiagram.LocalBook.SupportedExactly.models,
    `Concise.NativeIncidenceDiagram.LocalBook.SupportedExactly.single,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.on_points,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.certificate,
    `Concise.NativeIncidenceDiagram.LocalBook.Certificate.recover,
    `Concise.NativeIncidenceDiagram.RowPoint.equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_name,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_onto,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_alternative,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_stable,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_equal,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_edge,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_extensional,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_zero,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_pair,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_domain,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_value,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_spread,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_laws_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_negative,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_wiresOff,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_requests,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_sequent,
    `Concise.NativeIncidenceDiagram.LocalBook.Formula.eval_exchange,
    `Concise.NativeIncidenceDiagram.LocalBook.sequent_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.rule_provable,
    `Concise.NativeIncidenceDiagram.LocalBook.rule_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_rules,
    `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.concatenate,
    `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.saturate,
    `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.proof_or_failure,
    `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.carry,
    `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.valid,
    `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.check_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.feedback,
    `Concise.NativeIncidenceDiagram.LocalBook.before_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.extended_indexed,
    `Concise.NativeIncidenceDiagram.LocalBook.split_table,
    `Concise.NativeIncidenceDiagram.LocalBook.Indexed.next,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_loop_iff_triple,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.triple_iff_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.count_lower,
    `Concise.NativeIncidenceDiagram.LocalBook.level_monotone,
    `Concise.NativeIncidenceDiagram.LocalBook.level_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.union_agree,
    `Concise.NativeIncidenceDiagram.LocalBook.union_initial,
    `Concise.NativeIncidenceDiagram.LocalBook.union_original,
    `Concise.NativeIncidenceDiagram.LocalBook.union_certificate,
    `Concise.NativeIncidenceDiagram.LocalBook.union_complete,
    `Concise.NativeIncidenceDiagram.LocalBook.level_tables]
  for n in axiomFree do
    unless (env.checked.get.find? n).isSome do throwError "Missing constructive target {n}"
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "Unexpected axiom dependency in {n}: {ax}"
  let numerical := [`Int.add,`Int.mul,`Int.neg,`Int.sub,`Int.le,`Int.lt,`Nat.mul,`Nat.add,`Nat.sub,`Nat.pow,`Nat.lt,`Nat.le]
  for n in numerical do
    unless (env.checked.get.find? n).isSome do throwError "Missing numerical symbol {n}"
  let basic : List Name := [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.idempotent_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gate_output,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_rules,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_check,
    `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.check_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.refute_or_prove,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.countermodel,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.separation,
    `Concise.NativeIncidenceDiagram.LocalBook.Pressure.ground,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.radial_iff_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_loop_iff_triple,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.no_loop_iff_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.metric_iff_clean_stable,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_laws_iff,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_no_loop,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_definite,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_compact,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_quadrance,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_bounds,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_row_readings,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.imag_norm,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.finite_gaussian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.gaussian_unique,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.drawn_iff_gaussian,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.real_iff_fixed_drawing,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.mixed_metric]
  for n in basic do
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    for a in numerical do
      if deps.visited.contains a then throwError "External numerical operation {a} in {n}"
  let mut language : Array Json := #[]
  for n in pureNames do
    unless (env.checked.get.find? n).isSome do throwError "Missing language target {n}"
    let axes ← collectAxioms n
    unless axes.isEmpty do throwError "Axioms in the statement language {n}: {axes}"
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    let mut used : Array Name := #[]
    for d in deps.visited.toList do
      if forbidden.any (fun f => d.toString.startsWith f) || d == `Rat then
        throwError "Model dependency {d} in {n}"
      if d.toString.startsWith "Concise." then used := used.push d
    language := language.push <| Json.mkObj [("name",toJson n.toString),
      ("dependencies",toJson ((used.qsort Name.lt).map Name.toString))]
  for n in basic do
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    for d in deps.visited.toList do
      if forbidden.any (fun f => d.toString.startsWith f) || d == `Rat then
        throwError "Model dependency {d} in {n}"
  let mut statements : Array Json := #[]
  for n in axiomFree ++ [
    `Concise.NativeIncidenceDiagram.LocalBook.Three.row_laws,
    `Concise.NativeIncidenceDiagram.LocalBook.Three.metric_iff_stable,
    `Concise.NativeIncidenceDiagram.LocalBook.solution_exists,
    `Concise.NativeIncidenceDiagram.LocalBook.solution_isomorphism] do
    let some info := env.checked.get.find? n | throwError "Missing {n}"
    let roots := info.type.getUsedConstants
    for r in roots do
      let (_, deps) := ((CollectAxioms.collect r).run env).run {}
      let axes ← collectAxioms r
      unless axes.isEmpty do throwError "Axioms through {r} in statement {n}: {axes}"
      for d in deps.visited.toList do
        if forbidden.any (fun f => d.toString.startsWith f) || d == `Rat then
          throwError "Model dependency {d} via {r} in the type of {n}"
    statements := statements.push <| Json.mkObj [("name",toJson n.toString),
      ("type_constants",toJson ((roots.qsort Name.lt).map Name.toString))]
  let blocked : List Name := [
    `Concise.NativeRelationSelection.dimension, `Concise.NativeRelationSelection.accepts_iff,
    `Concise.NativeRelationSelection.repeats_iff, `Concise.NativeRelationSelection.stable_iff,
    `Concise.NativeRelationSelection.four_families, `Concise.NativeRelationSelection.history,
    `Concise.NativeSelection.dimension_of_selected, `Concise.NativeSelection.dimension_of_return,
    `Concise.NativeSelection.joint_iff_two, `Concise.NativeIncidence.single_probe,
    `Concise.NativeReturnObservations.first_dimension, `Concise.NativeReturnObservations.loop_iff,
    `Concise.NativeFamilySelection.selects, `Concise.NativeFourFamilySearch.only_complex,
    `Concise.NativeFourFamilySearch.normalized_selection,
    `Concise.NativeIncidenceClaims.exactly_seven, `Concise.NativeIncidenceClaims.seven,
    `Concise.NativeGeometricClaims.only_realized, `Concise.NativeJointConsistency.unique,
    `Concise.NativeIncidenceCalculus.classification, `Concise.NativeArchiveSearch.selection,
    `Concise.NativeIncidenceClaims.forced_inputs, `Concise.NativeClaimRecovery.geometric_iff]
  for n in blocked do
    unless (env.checked.get.find? n).isSome do throwError "Missing audit target {n}"
  let geometric := axiomFree
  let extraBlocked : List Name := [
    `Concise.NativeSelection.profile,
    `Concise.NativeSelection.kernel,
    `Concise.NativeIncidencePlane.KernelGraph,
    `Concise.NativeJointSigned.selected,
    `Concise.NativeIncidenceClaims.valid,
    `Concise.NativeClosureProof.raw_least,
    `Concise.NativeReturnObservations.power_zero,
    `Concise.NativeIncidenceDiagram.signed_iff]
  for n in extraBlocked do
    unless (env.checked.get.find? n).isSome do throwError "Missing audit target {n}"
  let roots := geometric
  let mut paths : Array Json := #[]
  for root in roots do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    unless (env.checked.get.find? root).isSome do throwError "Missing proof {root}"
    for n in blocked do
      if deps.visited.contains n then throwError "Unexpected theorem {n} in {root}"
    if geometric.contains root then
      for n in extraBlocked do
        if deps.visited.contains n then throwError "Unexpected shortcut {n} in {root}"
    let model := ["Concise.NativeCompleted", "Concise.NativeCauchyScalarInverse.",
      "Concise.NativeCauchyScalars.Scalar", "Concise.NativeCauchyScalars.ofSequence",
      "Concise.NativeCauchyScalars.sequenceSetoid", "Concise.NativeCauchyScalars.embed",
      "Concise.NativeSelection.", "Concise.NativeRelationSelection.", "Concise.NativeIncidencePlane.ChartMap",
      "Concise.NativeIncidenceDiagram.AxisData", "Concise.NativeIncidenceDiagram.MarkedChart",
      "Concise.NativeIncidenceDiagram.Journal.", "Concise.NativeIncidenceDiagram.TransferBook.meaning"]
    for n in deps.visited.toList do
      if model.any (fun s => n.toString.startsWith s) then throwError "Model dependency {n} in {root}"
      if axiomFree.contains root && (forbidden.any (fun s => n.toString.startsWith s) || n == `Rat) then
        throwError "Arithmetic or model dependency {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.Pressure.twenty || root == `Concise.NativeIncidenceDiagram.LocalBook.Pressure.valid then
      for n in deps.visited.toList do
        if n.toString.startsWith "Concise.NativeIncidenceDiagram.LocalCheck." ||
           n.toString.startsWith "Concise.NativeIncidenceDiagram.LocalBook.Three" then
          throwError "Circular reliance {n} in {root}"
    if root == `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.check_iff || root == `Concise.NativeIncidenceDiagram.LocalBook.Three.forced_check then
      unless deps.visited.contains `Concise.NativeIncidenceDiagram.LocalBook.ReplayRules.saturate do throwError "Missing saturation in {root}"
      for d in deps.visited.toList do
        if d.toString == "Concise.NativeIncidenceDiagram.LocalCheck.sound" ||
           d.toString == "Concise.NativeIncidenceDiagram.LocalCheck.run_sound" then
          throwError "Prior soundness proof in {root}"
    let cs := deps.visited.toList.filter (fun n => n.toString.startsWith "Concise.")
    paths := paths.push <| Json.mkObj [("root", toJson root.toString),
      ("project_dependencies", toJson ((cs.toArray.qsort Name.lt).map Name.toString))]
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if cohort.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  unless names.size > 0 do throwError "Empty ownership inventory"
  let mut rows : Array Json := #[]
  let mut theoremCount : Nat := 0
  for name in names do
    let some info := env.checked.get.find? name | throwError "Missing declaration {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing module {name}"
    let axes := (← collectAxioms name).qsort Name.lt
    unless axes.all (fun n => n == `propext || n == `Quot.sound || n == `Classical.choice) do
      throwError "Unexpected axiom in {name}: {axes}"
    match info with
    | .axiomInfo _ => throwError "Unexpected owned axiom {name}"
    | _ => pure ()
    let isTheorem : Bool := match info with | .thmInfo _ => true | _ => false
    if isTheorem then theoremCount := theoremCount + 1
    let statement ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr info.type).pretty 110
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString),
      ("type", toJson statement), ("is_theorem", toJson isTheorem), ("axioms", toJson (axes.map Name.toString))]
  let report := Json.mkObj [("status", toJson "passed"),
    ("constructive", toJson (axiomFree.map Name.toString)),
    ("arithmetic_exclusions",toJson (numerical.map Name.toString)),
    ("point_criteria",toJson (basic.map Name.toString)),
    ("geometric_roots", toJson (geometric.map Name.toString)),
    ("geometric_exclusions", toJson (extraBlocked.map Name.toString)),
    ("statement_checks", Json.arr statements),
    ("language_checks", Json.arr language),
    ("dependency_checks", Json.arr paths), ("excluded_theorems", toJson (blocked.map Name.toString)), ("owned_count", toJson names.size), ("theorem_count", toJson theoremCount),
    ("owned_modules", toJson (cohort.map Name.toString)),
    ("actual_imports", toJson modules), ("rows", Json.arr rows)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-polar-positivity/core-owners.json" report.pretty
  logInfo m!"Verified {names.size} owned declarations including {theoremCount} theorems"
