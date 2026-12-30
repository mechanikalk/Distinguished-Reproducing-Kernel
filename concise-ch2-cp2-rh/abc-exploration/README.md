# Base variation is exploratory

These six text files preserve a working idea outside the [abc proof](../abc/README.md). They are unaudited drafts. None is a Lean source in the package, an import, a supplier or a claim about what exact return selects.

The [digit comparison](../abc/DIGITS.md) uses a chosen representation. Its division equations fix the digits once a base and the factors have been specified. They place no condition on what must be kept fixed if the base changes. For instance, take the expansion $5=1\cdot4+1$ in base four. Holding its digits fixed at base five gives six. Holding the count fixed gives the digits one and zero. Both procedures obey division in the new base. Only the latter keeps the original count.

The first unsupported choice in the variation is to hold digits fixed and assign the base a unit change. The recurrence for a derivative and the product rule in these notes describe that choice. No proof identifies it with a comparison required by the two return equalities. In particular nothing says that the three resulting variations must still satisfy the original sum. This direction would need an independent reason to compare those variants of the same object.

A separate [comparison of the three images](../abc/AbcGap.lean) asks about all witnesses of the existing gap test on the original summands. It requires no base variation.
