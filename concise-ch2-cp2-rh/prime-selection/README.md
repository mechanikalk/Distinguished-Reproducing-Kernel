# Which prime update do the two readings determine?

[Selection](RHProbeSelection.lean#L25) and [the finite line theorem](RHProbeReturn.lean#L44) start with the same proposition as [polar_select](../polarization/RHPolarSelection.lean#L46). It consists of one positive entry and [the two local return equalities](../polarization/README.md#the-two-equalities). No transfer rule, field, frame, prime or trace zero is an input to either theorem.

**What is unique.** The two readings below determine a unique output up to agreement of rows. An independent description by unit, pairing and signed areas gives exactly the same outputs, even for candidates with no assumed linearity. The [old recurrence](../RHPrimeOrder.lean#L20) is a theorem about these readings.

**What is still a definition.** [PrimeProbe](RHPrimeProbe.lean#L25) specifies which points to compare and where the unit goes. [ProbeWalk](RHProbeWalk.lean#L25) takes the prime reading and the blank reading, in that order, as the next state. [ProbeTrace](RHProbeWalk.lean#L35) takes the diagonal sum. Exact return has yet to single out this experiment among all possible ways to use the selected tables. The result concerns finite internal traces. It supplies no identification with analytic zeta zeros.

## Two comparisons in the recovered plane

Use any perpendicular unit companion to the unit axis. Its existence is proved in the selection theorem. Let $d$ be a scalar and put $z=d^2$. The application takes $s+a=1$ and $a+d=s$, so $d=2s-1$. For a displacement $p$ put $n=pp^*$. The decoded pairing is linear in the first slot.

1. [Read](RHPrimeProbe.lean#L45) $T=\langle(d^*,p),(d,p)\rangle=(d^*)^2+n$ from the two faces.
2. Read $\langle(u,h),(T,1)\rangle=u(z+n)+h$. Repeat with the blank displacement $p=0$ to get $uz+h$.

Both readings are [independent of the frame](RHPrimeProbe.lean#L80). Thus on the input $(u,h)$ their ordered output $(y,j)$ satisfies

$$
j=h+zu,\qquad y=j+nu,\qquad
\binom{y}{j}=\begin{pmatrix}z+n&1\\z&1\end{pmatrix}\binom{u}{h}.
$$

[The equivalence](RHProbeStep.lean#L25) works even when the two readings use different frames. Primality plays no role in this local identity.

## Recovering the update from simultaneous restrictions

Let $p\ne 0$. The recovered norm has $n=n^*\ne0$. Call the proposed images of the basis $A=(x,k)$ and $B=(v,g)$. [The basis tests](RHProbeColumns.lean#L24) are

$$
 B=(1,1),\qquad \det(A,B)=n,\qquad
 \langle k,x\rangle-\langle k,k\rangle=nz.
$$

The determinant gives $x-k=n$. The pairing difference is therefore $kn^*=kn$. Cancelling $n$ gives $k=z$ and $x=z+n$. [Lean proves both directions](RHProbeColumns.lean#L32), and [the two actual readings give exactly these tests](RHProbeColumns.lean#L68).

Values on two basis vectors alone leave room for nonlinear changes elsewhere. For **any** proposed output $W=(y,j)$, [the two signed areas](RHProbeAreas.lean#L23) are

$$
\det(W,B)=nu,\qquad \det(A,W)=nh.
$$

These are the input areas against the respective basis vectors multiplied by $n$. They give $y-j=nu$ and $(z+n)j-zy=nh$. Substitution yields $nj=n(h+zu)$. Thus the ordered readings are the only possible output. Conversely they satisfy both areas. [area_recognizes_step](RHProbeStep.lean#L63) eliminates even the candidate columns from the test by existential quantification.

## Finite paths and the critical line

Start with the identity columns and repeat the readings along an arbitrary finite prime path. Adding column two to column one gives the former starting columns $(1,1),(0,1)$. The old corrected trace becomes the ordinary diagonal sum. Subtraction recovers the original columns. [probe_trace_iff](RHProbeWalk.lean#L115) proves equality of the two trace relations at each endpoint. It does not require different prime orderings to have equal traces.

[prime_probe_return](RHProbeReturn.lean#L44) constructs the turn, handles every such turn, and proves that every finite trace zero with the centered input satisfies $s+s^*=1$ and $s\ne s^*$. It supplies a zero for every internal Gaussian prime with its norm. [prime_probe_model](RHProbeReturn.lean#L92) has no hypotheses and exhibits $1+i$ with norm two and a trace zero. The proof of the line uses the [existing finite balance argument](../residual/RHResidualPass.lean).

## Verification

The [replay log](../verification/prime-selection/replay.txt) covers seven new files, four definitions and sixteen theorems. All twenty declarations have empty axiom lists. The checker rebuilt 83 source files using the prepared base, applied the existing [direct four-cycle patch](../audit/direct-cycle.patch) in a temporary directory, and replayed 6,687 declarations in an empty Lean kernel. It also checked recording 5,284 entire theorem statements and rejected a corrupted proof of `probe_selection`.

The [inventory](../verification/prime-selection/summary.json) compares all 3,266 entries of the original selection proof with the earlier ledger. The dependency closure of `probe_selection` contains none of `NormStep`, `PacketStep`, `PathTrace`, `Casimir`, `area_step`, `norm_energy` or `Critical`. The separate equivalence and line proofs use the existing recurrence. The general results require no Mathlib, Lean axioms or `Nat` dependencies. The concrete model uses inductive natural numbers.

Run `python3 -B prime-selection/check_selection.py` from the RH directory to verify saved evidence. With the [base prepared](../polarization/README.md#verification), append `--replay` to check the proofs afresh with one Lean process and a 9,536 MiB limit.
