# Recovering the frame before arithmetic

Run `python3 -B run.py /path/to/lean` with stock Lean as listed in compiler.txt. The checker starts in an empty kernel environment at trust level zero. It compares the newly elaborated input with the stored input, checks the terms and their dependencies, and rejects a damaged proof. The packed terms need no project imports. The source excerpts are supplied for reading.

The single root is ixc_frame. Given the reduced contact condition in source/InterInput.lean, it recovers the transverse turn, a normalized mark and the return at that mark. This step does not yet assert that a single turn commutes with all paired motions. The 210 declarations including 133 theorems omit scalar arithmetic, cubic tables, concrete models and the older input statements.
