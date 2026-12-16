# Unit selection and the two readings

The proof starts from the contact conditions in source/UnitInput.lean. Every nonblank row can serve as an initial reference. The admissible unit marks form one orbit under the symmetries of the complete contact relation. The new mark is recognizable by contact with itself or its opposite. The reconstructed positive scalar ray contains exactly one such row.

The theorem un_return records the recovery under either table and proves the previous scalar description before and after decoding the contacts. The theorem un_unique relates the two readings of any two solutions on one fixed relation. The theorem un_pointwise gives entrywise uniqueness when the two marks are names of the same row. All mathematical hypotheses remain visible in statements.txt.

Run `python3 -B run.py /path/to/lean` with Python 3 and the Lean build listed in compiler.txt. The checker compares the input definitions with the stored terms, rejects a corrupted proof and checks the dependency graph at trust level zero in an initially empty kernel. It then checks two recording rules with all theorem statements. The 939 direct declarations include 724 theorems. The second recording check adds one theorem, yielding 940 declarations and 725 theorems. The proof graph omits concrete models. The source excerpts are for reading. The packed terms suffice for replay.
