# Recovery with repeated names

Unpack a trusted copy and run `python3 -B run.py /absolute/path/to/lean` with the build listed in `compiler.txt`. The checker elaborates all four input formulas afresh, compares their bodies against the proof data and replays the abstract proof terms in an initially empty Lean kernel at trust level zero. It checks an invalid variant of the recovery theorem is rejected. It then checks a proof for every theorem at arbitrary depths of recording in the two tables under `rw_solution`.

Read `source/ReturnRowInput.lean`, `source/ReturnRowRecovery.lean` and `statements.txt`. The row condition alone yields the cyclic reading. A calibrated frame together with the row condition yields the original arithmetic and solution. The exact criterion for the solution permitting duplicate names is the row condition together with a system of codes for rows. Deriving such codes for every instance of the bare row condition is open.

This archive omits concrete models, Nat, Bool and historical comparisons. Source excerpts are included for inspection. To build every imported dependency from source use the larger project.
