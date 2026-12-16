# Local propagation before calibration

Use a trusted copy and the Lean build in `compiler.txt`. Unpack and run `python3 -B run.py /absolute/path/to/lean`. The archive contains just the dependencies of `ls_every` and `ls_repeat_all`. The checker reconstructs their proofs at trust level zero and rejects a deliberately corrupted theorem.

The result is conditional. Assuming the geometric base `cpx_base` and repetitions on the reference axis `ls_cycle`, every admissible pair preserves every reading. Each eligible first move admits all the tested repetitions. Neither standalone datum, unit calibration, solution predicate nor arithmetic operations enter this graph. The larger archive establishes how the local geometric conditions supply the base.

Read `statements.txt` for the exact hypotheses. The two source modules are provided for inspection. The archive replays only dependencies of the named roots. It omits other results in those modules. Compiling the source requires the rest of the project.
