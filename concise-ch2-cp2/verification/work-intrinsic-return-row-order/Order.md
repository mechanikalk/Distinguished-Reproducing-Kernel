# Ordering the fixed scalars

The only root of this small package is `ro_from_rows`. Its sole proof premise is the simultaneous condition `Concise.ContactInput.rows Q`, included in source/ReturnRowInput.lean. The exact type of the theorem appears in statements.txt.

Square roots come from two steps of one admissible motion. The involution and the quarter turn give a representation of a sum of two squares as a norm. Anisotropy of the recovered pairing excludes a sum of nonzero squares equal to zero. The resulting order on self-adjoint scalar rows is dense, with a unique nonnegative square root for each nonnegative. Any competing positive cone that decides signs on nonzero fixed scalars, excludes zero, and is closed under addition and multiplication must agree there.

Unpack a trusted copy and run `python3 -B run.py /absolute/path/to/lean` with the Lean build in compiler.txt. The checker compares the fresh input with its saved body, replays just the required proof terms in an empty kernel at trust level zero, and rejects a corrupt proof. It also compares the complete dependency graph to the saved evidence. No project checkout is required. The source excerpts cover this extension. Rebuilding the source modules requires the preceding Lean packages.
