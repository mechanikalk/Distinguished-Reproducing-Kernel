# Two axes from contacts

Run `python3 -B run.py /path/to/lean` with the stock Lean version listed in compiler.txt. The checker starts from an empty environment at trust level zero. It checks the three input definitions afresh against the stored terms, replays the proofs, rejects a corrupt proof and checks the dependency graph. The sources included here are excerpts for inspection. Replay uses the packed terms and needs no project imports.

The condition in source/InterInput.lean uses five initial witnesses. Local contact symmetries are still required in one branch of the shift test. It does not supply a dedicated symmetry between the axes or assert any commuting squares. The result ixc_select constructs a symmetry exchanging the two normalized marks, returning every row after two applications, and commuting with every paired motion. The relation on the original labels stays fixed.

The proof of the transverse direction and normalized marks precedes arithmetic. The proof that a single interchange works for every motion then uses addition, the action of the scalars and the two-coordinate formula for comparisons. None of the earlier comparison tables or concrete models is needed. The equivalences ixc_iff and ixc_previous quantify over the witnesses. The list of roots and their exact statements is in statements.txt.
