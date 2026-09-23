# Off-Diagonal Closure and the Response Operator

Companion to the joint-Gram and width-exhaustion notes. This derives exact
reduction equations and a finite-packet response diagnostic. It does not
construct the missing global compact-kernel arithmetic operator.

## Identities Being Tested

1. Retain the full joint Gram matrix with actual mixed block B = F*E.
   In the columns (F-E, E), the mixed residual is B-M, where M = E*E.
   Closure is B=M; it must not replace the calculated block by declaration.
2. On closure, D=F-E=(I-P_E)F and D*D=G-M. The projection is calculated
   from the actual arithmetic synthesis, not from a clipped spectrum.
3. A global positive realization would force A Dg = D(-i g') and must
   preserve the full response range under its unitary group.
4. For a finite packet, calculate q=<g,g>, h=<g,Pg>, k=<Pg,Pg> from the
   same arithmetic form. Its normalized response is q^(-1/2)h q^(-1/2).
   The omitted-direction Gram is q^(-1/2)(k-h*q^(-1)h)q^(-1/2), where h*
   denotes the adjoint. Real eigenvalues do not imply zero leakage.

The note also derives the full graph equation C*+LZ-ZH-ZCZ=0 and the
corresponding response. It does not invent values for the ambient blocks.

## Reproduction

Requires NumPy and the existing `audit_joint_gram.py` in this scripts folder.
No SciPy or arithmetic zero data is used.

```sh
python3 -B closed_response_operator.py --json /tmp/closed-response.json
python3 -B -m unittest -q test_closed_response_operator
```

Ten tests cover mixed-block congruence, closure orthogonality, rejection of
an indefinite Gram matrix without clipping, actual projection versus
assumed closure, finite transport leakage, an exactly invariant control,
arithmetic quadrature refinement, degree-three compact kernel sections,
and the full graph cancellation equation. Control examples are algebraic
tests, not proposed arithmetic operators.

The default packet consists of four smooth Legendre-weighted bump functions
supported in (-0.9,0.9), inside the independently certified width-two window.
Prime-power norms 2,4,5 enter, including the split norm-five multiplicity.
The arithmetic expression is evaluated by Fourier quadrature on a padded
domain, with exact endpoint derivative factors a_+(Pg)=i a_+(g)/2 and
a_-(Pg)=-i a_-(g)/2.

`closed_response_diagnostic.json` records the matrix and numerical leakage.
Its compression eigenvalues are packet-dependent approximations, not
claimed arithmetic zeros. The quadrature is not an interval certificate.
Changing the padding and sampling is tested separately. The finite packet
is not expected to be invariant; its leakage must be retained, not
discarded to declare closure.

The arithmetic packet is restricted to support width below log(13), for
which its fixed Gaussian prime packet is complete.

## Manuscript

- `../tex/main-off-diagonal-closed-response.tex`
- `../pdf/Off_Diagonal_Closure_Arithmetic_Response.pdf`

The only new derived operator values are finite-packet compressions.
The global synthesis identities and kernel transport remain research tasks.
Earlier manuscripts and certificates are not changed by this note.
