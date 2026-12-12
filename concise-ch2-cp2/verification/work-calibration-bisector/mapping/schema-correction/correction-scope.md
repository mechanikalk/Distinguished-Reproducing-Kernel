# Bounded schema and evidence-refresh correction

The first mapper dry run failed before writes because all twelve sealed route specifications omit the optional `forbidden_prefixes` key. They contain the exact keys `root`, `required`, `forbidden`, and `forbidden_name_fragments`. The corrected mapper preserves the required lists and fragment guards, validates the allowed route schema, and treats an absent optional prefix list as empty. It does not alter any sealed mapping-plan field or mathematical correspondence.

The pre-existing evidence refresher additionally assumed all original files, including Finder metadata, were unchanged. Its successor replaces that gate with the previously reviewed strict source/metadata checks and applied-adjustment binding. Its locator/report-only mutation logic and complete backward replay equality guard remain unchanged.

The two new entry points import the byte-pinned, previously independently reviewed metadata_snapshot helper and verify all eight predecessor helper hashes before preparing work. Neither the original eight-helper cohort nor its review is edited. A separate correction-review SHA is required by each CLI and binds exactly the new mapper, new refresher and correction_guards module. The old refresher and unchanged source checker are pinned too.

The complete mapper prepare path passed against the current fresh main report and sealed ready plan. The complete refresher prepare path passed using that exact prospective mapped ledger in memory, yielding 207 report-metadata changes with counts/statuses unchanged at35/136/3. No main ledger write occurred. This preparation probe does not claim that the separate CLI review gate has run; that gate requires the forthcoming independent correction review.

All current and predecessor artifact hashes remain in predecessor-pins.json. Root should run the reviewed new mapper with the already sealed ready plan, then run the reviewed new refresher. Both default to no-write previews. Subsequent source checking and finalization still use the existing unchanged checker and reviewed finalizer workflow.
