# Surviving comparisons

The columns mark transitive dependencies of the three independently replayed theorems. The first is conditional selection, the second is the exact criterion, and the third is the singleton example. Every row links to the declaration. The complete [kernel inventory](probes/declarations.jsonl) includes generated declarations and inherited proofs.

| Declaration | Kind | Selection | Criterion | Singleton |
| --- | --- | --- | --- | --- |
| [Survival.distinct_iff](SurvivalCell.lean#L45) | theorem | yes | yes | – |
| [Survival.singleton_iff](SurvivalCell.lean#L62) | theorem | – | – | yes |
| [Survival.full_iff](SurvivalCell.lean#L81) | theorem | yes | yes | – |
| [Euclid.singleton](SurvivalEntry.lean#L27) | theorem | – | – | yes |
| [Euclid.recorded_survival](SurvivalEntry.lean#L52) | theorem | – | – | – |
| [Survival.Coupled](SurvivalMotion.lean#L45) | def | yes | yes | yes |
| [Survival.move_pair](SurvivalMotion.lean#L48) | theorem | yes | yes | yes |
| [Survival.coupled](SurvivalMotion.lean#L64) | theorem | yes | yes | yes |
| [Survival.two_inputs](SurvivalMotion.lean#L77) | theorem | yes | yes | yes |
| [Survival.forces_meeting](SurvivalMotion.lean#L83) | theorem | yes | yes | yes |
| [Survival.coupled_iff](SurvivalMotion.lean#L90) | theorem | yes | yes | – |
| [Mesh.keep_origin](SurvivalOrigin.lean#L27) | theorem | – | – | yes |
| [Mesh.misses_at_marks](SurvivalOrigin.lean#L59) | theorem | – | – | yes |
| [Euclid.origin_survives](SurvivalOrigin.lean#L92) | theorem | – | – | yes |
| [Survival.criterion](SurvivalSelection.lean#L46) | theorem | yes | yes | – |
| [Survival.uniform](SurvivalSelection.lean#L66) | theorem | – | – | – |
| [Survival.select_survival](SurvivalSelection.lean#L84) | theorem | yes | – | – |
| [Survival.existence](SurvivalSelection.lean#L111) | theorem | – | – | – |
