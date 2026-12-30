# Seven copies of the norm-two prime

[Projection theorem](README.md) · [Exact coordinate check](test_coordinates.py) · [Prime recurrence](../hp-prime/HJRecurrence.lean#L37)

**The scalar domain matters for completeness even on a finite order.** With $p=1+i$ repeated seven times, the original signed pair accounts for $1/7$ of the midpoint mass. Every additional zero of this trace would supply a root of a particular irreducible cubic. The phenomenon appears before considering an infinite collection of orders.

The [repetition theorem](../hp-repetition/HXReturn.lean#L32) now proves the mass law in Lean for all prime powers. Its [seventh-power witness](../hp-repetition/HXSeventh.lean#L42) gives $1/14$ per sign and a strict residual of $6/7$. The calculation below gives the polynomial in coordinates. The cubic exclusion and its application to the scalar domain of a particular Lean model remain outside the kernel replay.

## What the walk measures

Write $x=z+3$ for the one-step trace, with $z=d^2$. The recovered norm is two. With $\tau_j$ the trace after $j$ repetitions, the [prime comparison](../hp-prime/HJRecurrence.lean#L37) gives

$$
\tau_0=2,\qquad \tau_1=x,\qquad \tau_{j+2}=x\tau_{j+1}-2\tau_j.
$$

The position $v_j$ of the second column satisfies the same recurrence with $v_0=0$ and $v_1=1$. Indeed the [step](../hp-coefficient/README.md#one-order-and-two-shifts) has $v_{j+1}=2v_j+g_{j+1}$ and $g_{j+1}=g_j+zv_j$. Eliminating $g_j$ gives the claim. Seven steps give

$$
\begin{aligned}
\tau_7 &= x^7-14x^5+56x^3-56x
       = 8x f(x^2/2),\\
f(y)&=y^3-7y^2+14y-7,\\
v_7 &= x^6-10x^4+24x^2-8 .
\end{aligned}
$$

At $x=0$, the old zero $z=-3$ survives as predicted by the [odd-power law](../hp-prime/HJParity.lean#L50). The measured midpoint is $-8$. The linear coefficient in $z$ is $-56$. The two signs $h=\pm\sqrt3$ therefore have

$$
s=\frac{-8}{-56}=\frac17,\qquad w_+=w_-=\frac1{14}.
$$

The [full-column comparison](HWCombine.lean#L44) identifies their sum with the position component $D$. Its squared gap from the unit observation is $1-s=6/7$. The [coordinate check](test_coordinates.py) constructs the two projections on the fourteen positions and fourteen responses. It tests the cancellation of every response, the two masses and the vanishing of the residual's pairing with both lifted states.

## The other factor

Consider coordinates in a union of successive quadratic extensions starting from the rationals. This is the scalar issue raised by the [rational base, quadratic stages and complexification](../../concise-ch2-cp2/verification/work-field-witness/README.md#L25) in the project. Adding $i$ can itself be a quadratic step.

A rational root of the monic cubic $f$ would be an integer dividing seven. None of $1,-1,7,-7$ works. A single quadratic extension cannot introduce its first root. If a root $y$ is new, conjugation over the preceding field gives a second, distinct root $y'$. The third root $7-y-y'$ then lies in the preceding field, since $y+y'$ does. This contradicts the absence of any root there. Every entry in the union appears at some finite stage, so no entry supplies a root of $f$.

In such coordinates a zero with $x\ne 0$ would give the forbidden root $x^2/2$. Only $z=-3$ remains. An observed eigenvalue would force a trace zero and the two available signs already have their uniquely measured components. Extending this order by treating every repetition as a new independent state cannot remove the gap.

The connection to the missing cube root of two is the same degree obstruction. Here the obstructing polynomial is $f$, whereas the earlier problem asks for a root of $y^3-2$. No equality between those roots is suggested. The argument is specific to the stated scalar construction. It makes no claim that every realization of the datum omits either root.

The [exact quotient calculation](../hp-repetition/test_coordinates.py) retains the entire trace polynomial. In that calculation the six other position projections add up to the missing component at every coordinate. It gives a test for any proposed extension that supplies the roots and preserves the measured columns.

## Consequence for the research plan

Before requiring recovery of a unit from all eigenstates, identify the scalar extension or completion on which that requirement is being tested. A useful next check is to recover the missing directions by comparisons of the original observation and its successive outputs, without using a root as input. One must then show which extensions preserve the old pairings, whether the missing weights are recovered and how alternatives compare. The extra zeros of a finite walk would still require an independent arithmetic identification before contributing to the Hilbert–Pólya spectrum.
