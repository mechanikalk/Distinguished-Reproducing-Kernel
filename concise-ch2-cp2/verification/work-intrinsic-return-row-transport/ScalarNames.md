# Which scalars does a returning table determine?

Let $Q$ be the contact relation and $e$ a unit mark obtained from a solution. A name stands for its entire contact row. We write $x\sim y$ when the rows agree at every column.

The following two definitions use only the marked relation. They can be read before we have constructed either addition or multiplication. In the notation below, membership is understood up to agreement of rows.

$$
\mathbb C_{Q,e}=\{x:x\sim e\ \lor\ \neg\exists k\, (Q(e,k)\land Q(x,k))\}.
$$

To compare two cells $(a,b)$ and $(c,d)$, move $b$ and $d$ together by any one of the paired motions of the datum. Call the cells **matched** if the resulting contacts always have the same answer. The second label is

$$
\mathbb R_{Q,e}=\{x\in\mathbb C_{Q,e}:(x,e)\text{ and }(e,x)\text{ are matched}\}.
$$

In particular, the definition of the real line is an exchange test. The Lean definitions are [complexRow and realRow](TransportInput.lean). The choice of name for the unit row is immaterial. The two output tables recover the same unit row.

## What the labels mean

[The scalar reconstruction](TransportNames.lean) proves that the first test specifies the scalar axis and the second specifies exactly the fixed scalars of the recovered involution. There is a row $i$ with $i^2=-1$ and $i^*=-i$. Relative to this choice, each complex row has a unique representation

$$
x=u+iv,\qquad u,v\in \mathbb R_{Q,e}.
$$

Thus it is appropriate to call the lines the **real and complex scalars of the marked solution**. Within a discussion of one solution we can suppress the indices by declaring that convention. The usual complete real field and its complexification are distinct reference objects in the question of identification.

## A distinction visible from inside the solution

Consider the question whether the compact table ever returns the doubled unit in its unit column. The [unit column theorem](TransportScalar.lean) proves

$$
\big(\exists x,\ K(x,e)=1+1\big)\ \longleftrightarrow\
\big(\exists r\in\mathbb C_{Q,e},\ r^3=1+1\big).
$$

If the entry occurs, take $r=1+h(x,e)$. In the other direction take $x=(r-1)e$. This equivalence can be checked on the recovered operations. It uses no comparison with a pre-existing number system.

[Two inhabited examples](TransportBoundary.lean) agree on the existence of $i$, the unique decomposition, closure under square roots, exact transport, the two cubic readings and the law of composition. One returns the doubled unit and the other does not. [The proof of the examples](TransportRoot.lean) connects the earlier concrete models to the same addition and multiplication used in the present theorems. [Both conclusions are recorded](TransportModels.lean) in the corresponding solutions.

## The role of an external definition

A comparison requires specifying what would count as an identification. In [tn_compare](TransportBoundary.lean) the reference consists of any type, a unit and two binary operations. A correspondence covers both scalar domains, matches the units, and preserves and reflects the two operations on corresponding entries. Any isomorphism of unital fields supplies such a correspondence.

The theorem **tn_transfer** proves that the internal equation for a cube root of the doubled unit holds exactly when the equation holds on that reference. No field laws or existence result for the reference are used. Consequently **tn_obstruction** rules out one fixed reference for all the marked solutions. It does not rule out particular solutions being isomorphic to particular references.

This is a mathematical obstruction even before choosing a foundation for the reference field. The construction of the intrinsic names, the transfer proof and the two examples use no externally supplied real or complex field. Lean's type theory still supplies the rules of inference. The theorem leaves open which additional consequence of the intended datum could distinguish the completed field.
