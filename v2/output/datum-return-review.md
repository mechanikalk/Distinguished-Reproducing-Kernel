# When does one contact determine a whole table?

Start with the equivalence in [RRContact, lines 103–116](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRContact.lean#L103). Given the two return laws below, an admissible witness $U$ reproducing a scalar $n$ and an admissible test $T$ satisfy

$$
  U \star (T \star U) = Q
  \quad\Longleftrightarrow\quad T(n,e).
$$

The left side asks for agreement at **every entry** of the table. The right side tests **one entry**. For a scalar whose row has a positive entry, the proof constructs a unique such $T$, independent of the reproducing witness $U$. It does this before interpreting the test as multiplication by a reciprocal.

## What is given

Take a type $X$ and a yes-or-no relation $Q$ on it. A positive entry means that $Q(x,y)$ holds. Two names represent the same row when all their answers agree. The direction $A_k$ contains the names whose rows either agree with row $k$ or share no positive column with it. [Directions, lines 8–14](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/Directions.lean#L8) gives the definitions.

At a unit $e$, a scalar is a name in $A_e$. Its row is **inhabited** if some column gives a positive entry. **Arithmetic positivity** is a later, stronger condition on the recovered scalar. See the [glossary and original formulas](#reading-the-inherited-notation).

The [input to polar_select](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/polarization/RHPolarSelection.lean#L46) has three clauses.

1. There is at least one positive entry.
2. For every $x,k,t$, the entry $Q(k,t)$ holds exactly when a blank row $o$ and names $d,z$ exist with the links $(x,k)\sim(d,o)\sim(x,z)$ and $Q(t,z)$. Here each link means agreement under all tests invariant under the specified joint projections. The precise condition is [ActiveLink](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/profiles/RHViews.lean#L21).
3. For each $Q(e,e)$ and each $x$ in $A_e$, there exists a common witness $U$, either empty or admissible, such that $S(x,a)$ agrees with $(U\star(S\star U))(e,a)$ for **every** admissible $S$ and **every** $a$ in $A_e$. The witness may depend on $e,x$ and need not be unique. The same witness must work for all the tests and columns together. See [RRReads](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRView.lean#L27).

[SameViews](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/profiles/RHViews.lean#L15) defines admissibility by matching the collections of complete visible rows and columns in each direction. [ReadThrough](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/profiles/RHViews.lean#L31) defines $R\star S$ by matching the entire $R$-row at the input with a $Q$-row and reading $S$ at a matching name. A unit is a name with $Q(e,e)$. Its existence is proved.

## How to read the proof

**Recover the test.** [rr_sweep](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRContact.lean#L64) shows that varying the middle test reaches every admissible view exactly once. Choose the middle test giving $Q$. Evaluating at $(e,e)$ gives $T(n,e)$. Conversely that contact forces agreement at $(e,e)$, and the earlier [rigidity theorem for a shared entry](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/pencil/RHPencilPin.lean#L92) extends agreement to the entire table. [rr_contact](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRContact.lean#L130) proves existence and uniqueness.

**Why the square appears.** For an arithmetically positive scalar $n$, the selected test takes the row at $n$ back to the unit row. This pins its image of the unit to $u=1/n$ by [rr_undo_unit](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRView.lean#L78). When that same test serves as the repeated witness, [rr_sign_square](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRView.lean#L108) proves that it reproduces exactly the row $u^2$. Allowing a different witness for each target would admit [every scalar](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRView.lean#L151).

**Recover the graph.** A prescribed split takes a parent $t$ to $ut$ and $(1-u)t$. This leaves the starting row free. [rr_same_iff](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRSelection.lean#L69) characterizes the graph on the internal count indices by asking whether the **same view** advances every first successor and reproduces the base. The proof constructs a graph satisfying both roles. Its base is $u^2$, giving

$$
W_{k,j}(n)=u^2u^k(1-u)^j.
$$

For $n=3$ the base is $1/9$, with children $1/27$ and $2/27$. Starting instead at $1/27$ preserves the split and gives $1/81$ and $2/81$. The advancing view still acts by $1/3$. Applying it twice to the unit gives $1/9$, so it fails to reproduce the shifted base. See [RRScale](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRScale.lean#L20). The [unordered child test](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RREither.lean#L53) starts with the arithmetic base already fixed.

**What remains free.** [rr_phase_compare](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRTurnPhase.lean#L127) compares two perpendicular motions. Their first images determine a unique norm-one scalar up to row equality, and that same scalar relates all corresponding images.

**Read the public theorems.** [rr_direct](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRDirect.lean#L115) constructs the graph and proves the characterization. [rr_return](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRReturn.lean#L66) recovers the result by reading back the contact relation from either face of the selected pair at the same unit. [native_mixed](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/adjoint-return/NativeMixed.lean#L62) exhibits an important distinction. In coordinates, $p=1+i$ and $d^*p=1$, while $p^*p=2$. The partner adjoint returns the unit. The original adjoint misses every nonzero row. Applying [reciprocal_loop](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/RHAdjoint.lean#L44) extends the partner calculation to arbitrary rows. The example concerns the recovered tables. It makes no identification with a classical zeta zero.

## Check the evidence

Extract the [review packet](datum-return-review.zip) and run `python3 -B check_saved.py` from its top folder with Python 3.11 or later. It checks the recorded input statements, source fingerprints, dependencies and rejection tests offline. The two closed examples use the earlier field model and Lean's natural numbers. The three general proofs inherit the logical foundation of `polar_select` and add no axioms or host declarations.

The [verification guide](#verification) gives separate instructions for Lean kernel replay. The downloadable reading copy includes the unchanged published Lean files at [ce7b695e7](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7), the portions of [4fe8bb34e](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69) used by the saved checks, locally clarified documentation and an offline launcher. Full replay needs the original Git objects and pinned compiler.

# Reading the inherited notation

The packet includes the [selection statement](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/polarization/RHPolarSelection.lean#L46) and the definitions of [directions](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/Directions.lean#L8), [views, links and composition](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/profiles/RHViews.lean#L11). The excerpts below give the earlier source definitions behind the arithmetic notation. They are reading aids. The original build replays compiler-specific proof terms.

## Rows, directions and scalars

An origin is a blank row. Equality of rows tests all columns. A scalar aligned with the unit has the same row as some name radial to that unit. This allows distinct names with identical entries.

[Blank and radial rows](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-common-motion/proofs/Datum.lean#L15-L18)

```lean
def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z
```

[Row equality](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-common-motion/proofs/Datum.lean#L35-L35)

```lean
def SameRow (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z
```

[Alignment](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-common-motion/proofs/Datum.lean#L99-L100)

```lean
def Aligned (Q : X → X → Prop) (x y : X) :=
  ∃ z, Radial Q x z ∧ SameRow Q z y
```

## Arithmetic positivity and counting

An arithmetically positive row is a nonzero square of a self-adjoint scalar. A positive table entry is simply a true instance of $Q(x,y)$. The contact argument uses an inhabited scalar row. The reciprocal calculation uses arithmetic positivity.

An internal count belongs to every predicate containing all zero representatives and closed under taking a successor. This is the domain for the indices $k,j$.

[Nonzero squares](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderBase.lean#L38-L43)

```lean
def ro_real_square (Q : X → X → Prop) (e o a : X) :=
  ∃ x, am_star Q e o x x ∧ am_mul Q e o x x a

/-- Strict comparison on the fixed axis will use nonzero squares. -/
def ro_positive (Q : X → X → Prop) (e o a : X) :=
  ro_real_square Q e o a ∧ ¬ SameRow Q a o
```

[Counts](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-return-row-order/ReturnOrderCount.lean#L39-L41)

```lean
def rc_count (Q : X → X → Prop) (e o x : X) :=
  ∀ S : X → Prop, (∀ a, SameRow Q a o → S a) →
    (∀ a b, S a → IntrinsicSum Q a e b → S b) → S x
```

## Operations on representatives

The notation $a x=y$ abbreviates a relation. The zero case is explicit. Otherwise the same motion $H$ sends $e$ to $a$ and $x$ to $y$. Its partner $J$ witnesses the adjoint by sending $b$ to $e$.

[Intrinsic addition](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-common-motion/proofs/Datum.lean#L58-L59)

```lean
def IntrinsicSum (Q : X → X → Prop) (x y z : X) :=
  ∃ T, ProbeSum Q T ∧ T x y z
```

[Paired motions](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-return-positive-lab/ReturnPositiveLabMotion.lean#L37-L39)

```lean
def pmv_pair (Q H J : X → X → Prop) :=
  LineMotion Q H ∧ LineMotion Q J ∧
  ∀ {x y u v}, H x u → J y v → Q x y → Q u v
```

[Multiplication](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticAction.lean#L80-L81)

```lean
def am_mul (Q : X → X → Prop) (e o a x y : X) :=
  (SameRow Q a o ∧ SameRow Q y o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ H x y
```

[Adjoint](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-return-row-arithmetic/ReturnArithmeticStar.lean#L38-L39)

```lean
def am_star (Q : X → X → Prop) (e o a b : X) :=
  (SameRow Q a o ∧ SameRow Q b o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ J b e
```

## The solution used by helper lemmas

The selected tables $K,L$ reproduce the relation through their links. The public proof [rr_direct](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/RRDirect.lean#L115) obtains its solution from [polar_select](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/polarization/RHPolarSelection.lean#L46) and extracts the marked frame and table formulas. This supplies the hypotheses of the helper lemmas. The recording step follows the proof of the arithmetic statements.

[Solution and marked comparison](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2/verification/work-intrinsic-return-row-area/RowAreaReturn.lean#L42-L47)

```lean
def rax_fixed (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (∃ o f M D P, rw_marked Q e o f M D P) ∧ rax_observe Q e K L

def rax_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (Equivalent Q (Links K) ∧ rax_fixed (Links K) e K L) ∨
  (Equivalent Q (Links L) ∧ rax_fixed (Links L) e K L)
```

## Verification

### Check the saved evidence offline

From the top of this review packet run `python3 -B check_saved.py` with
Python 3.11 or later. The launcher uses the bundled sources, saved kernel
records, fingerprints and the original rejection tests. It needs neither
Git nor Lean. Passing these checks confirms agreement with the recorded
evidence. It does not recheck proof terms.

### Replay the proofs in Lean

Use a Git checkout of [the original repository](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel)
at `ce7b695e7a093bcfefbcbac71d74f82e2c0486a7` for this step. The reading
packet omits the full build tree. Both of the following objects should be
available in the checkout. The first supplies the selection sources,
the second the modular proof archive.

```sh
git cat-file -e '4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69^{commit}'
git cat-file -e '77923b8e59525c5efb65dda1de41e2c162833c87^{commit}'
```

If either object is missing, fetch the selection branch and repeat the
two checks. A shallow clone may need more history.

```sh
git fetch --no-tags origin refs/heads/codex/kernel-selection
# If a shallow copy still lacks the older checkpoint
git fetch --no-tags --deepen=12 origin refs/heads/codex/kernel-selection
```

The [modular builder](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/77923b8e59525c5efb65dda1de41e2c162833c87/concise-ch2-cp2-modular/check.py#L16-L18)
requires a specific Lean 4.29.1 executable for Apple silicon. The
serialized proof terms are compiler-specific. If the binary lives
elsewhere, set `MODULAR_LEAN` to its absolute path. Check the hash
before starting.

```sh
export MODULAR_LEAN="${MODULAR_LEAN:-$HOME/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean}"
printf '%s  %s\n' b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997 "$MODULAR_LEAN" | shasum -a 256 -c -
```

The guard uses one Lean process at a time and a 9,536 MiB limit.
It needs process-list access through `/bin/ps`. Let any other Lean or
Lake jobs finish. From the repository root run

```sh
cd concise-ch2-cp2-rh/verification/datum-return
python3 -B check_returns.py --replay
```

The checker stages the pinned sources, applies the earlier
[cycle patch](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69/concise-ch2-cp2-rh/audit/direct-cycle.patch) and replays the dependencies
in an empty kernel. To reuse the compiled predecessors, add
`--prepared /absolute/path/to/.build/base/.build/compact`. This option
still requires the two Git objects and the pinned executable. Both
new packages are compiled in either mode.

The public statements can be inspected in the [weight proof guide](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/reciprocal-return/README.md)
and [adjoint proof guide](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/ce7b695e7a093bcfefbcbac71d74f82e2c0486a7/concise-ch2-cp2-rh/adjoint-return/README.md).
