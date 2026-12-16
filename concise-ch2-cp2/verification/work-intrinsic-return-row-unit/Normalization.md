# Recovering a unit without a period hypothesis

The input in source/UnitInput.lean is the old sentence in source/ReturnRowInput.lean with one period condition removed. The theorem un_rows produces the earlier normalized data. The theorem un_iff gives both implications after existential quantification over the starting marks. The reference and the selected unit need not agree.

The selection uses the intermediate point on a two-step path to the incoming contact. Its proof uses no scalar arithmetic. The graph includes both input definitions. The period lemma itself has no dependency on the older marked condition.

Run `python3 -B run.py /path/to/lean` inside the extracted directory with Python 3 and the build listed in compiler.txt. A stock Lean checker elaborates the two input definitions afresh, compares them with the stored terms, checks a corrupted proof is rejected, and replays 207 declarations including 129 theorems at trust level zero in an initially empty kernel. See statements.txt for the exact claims. The source excerpts are for reading. No other project files are needed for the replay.
