# Exact symmetry, one triangle and arithmetic

## Which symmetry is required?

Let $Q$ be a binary incidence relation. A bridge is a relation covering both sides and preserving incidence in both directions. Call a bridge radial when it moves each point along its own ray. A dilation probe of a pair $(x,y)$ asks whether some image of $y$ under a specified dilation is incident with $x$. Agreement of two pairs means agreement for **every** dilation.

[RadialInvariance](NativeTriangleInvariant.lean) says that every radial bridge preserves those answers at every pair. Its definition takes just $Q$. It quantifies over a family of motions determined independently of the labels to be recovered. Checking only motions already defined to preserve the kernel would give a tautology.

Under the [seven plane conditions](../work-native-intrinsic-tests/tests.md) at $e,f,o$, Lean proves these statements equivalent.

1. Radial invariance of $Q$.
2. Whenever a radial bridge and a probe-preserving motion agree at $e$, they agree everywhere on its ray.
3. Multiplication on the recovered scalar ray is commutative.
4. Every radial bridge preserves every label of the constructed compact cubic kernel.
5. Every radial bridge preserves every label of the constructed opposite kernel.
6. Every radial bridge carries the compact comparisons $(x,e)$ to equal labels, for $x$ on the unit ray.
7. There exists a formal datum with the given incidence and marks.

The [agreement proof](NativeTriangleCommute.lean) compares left and right multiplication by each norm-one scalar. [Left multiplication](NativeTriangleLeft.lean) gives a radial incidence bridge. [Right multiplication](NativeTriangleRight.lean) preserves all directed pairings. Both send the unit to the same point. Agreement on the entire ray therefore makes every norm-one scalar central. The earlier Cayley transform gives commutation with the scalars whose adjoint is their negative. Decomposing twice each scalar into its trace and skew part, and cancelling two, yields commutation everywhere.

The [kernel proof](NativeTriangleKernel.lean) requires care because equality of cubes need not identify the original scalars. A radial bridge corresponding to a unit $u$ carries the column value $(1+x)^3$ to the conjugated value $u(1+x)^3u^*$. Equality makes $u$ commute with every cube. [Taking differences](NativeTriangleCubes.lean) recovers commutation first with $x(x+1)$ and then with $x$.

$$
(x+1)^3-x^3-1=3x(x+1),\qquad
x(x+1)-(x-1)x=2x.
$$

The nonzero factors two and three come from the earlier geometric proof for generated marks. The [opposite kernel](NativeTriangleOpposite.lean) uses the opposite of the second argument and reciprocal labelling with zero sent to zero. On incidence bridges the two kernel preservation laws are equivalent.

For a **supplied** kernel $K$, [reproduces_datum](NativeTriangleReturn.lean#L57) takes $Q$ from its edges. The test still requires the plane conditions, equality of labels at pairs with identical probe answers, calibration $K(x,e)=(1+x)^3$ along the scalar ray, and preservation of that column by radial bridges. Each is necessary and their conjunction suffices. Equality of the probe answers propagates the calibration. Preservation of the column then forces preservation of the entire kernel. This distinguishes exact label recovery from merely having the same symmetry group.

## How one triangle determines the scalars

For coordinates one needs a quarter-turn image $i$. [RigidFrame](NativeTriangleMotion.lean) asks that the two sorts of motion above agree on the whole unit ray if they agree at $e$ and $i$. This apparently weaker agreement premise suffices. First apply it to multiplication by $i$ on both sides. These motions agree at $e$ and $i$, so $i$ commutes with all scalars. Next apply it to any norm-one scalar $u$. Its two motions now agree at $i$ because $i$ is central. This proves [commutativity](NativeTriangleRigidity.lean#L53) and recovers the earlier one-point agreement law. There is no assumed count of quarter turns.

For either derived comparison graph $A$, the [equivalent measurement test](NativeTriangleSelection.lean#L56) consists of the following requirements.

* The unit comparisons satisfy $A(x,e)=A(e,x)$ on the scalar ray.
* An axial point $i$ satisfies $A(o,e)=A(o,i)=A(i,e)$.
* For antipodes $x,-x$ on this ray, equal readings at both $e$ and $i$ imply $x=-x$.

[Unit reciprocity](NativeTriangleUnit.lean#L44) forces reciprocity on the entire graph. It makes represented norms central. For a skew scalar $x$, the difference $w=ix-xi$ is skew and anticommutes with $i$. The points $w,-w$ then give the same two comparisons. [Antipodal separation](NativeTriangleBlind.lean) forces $w=0$. This supplies the missing commutation with $i$. In the reverse direction [three comparisons](NativeTriangleSeparate.lean) distinguish any two axial points. Recognizing an arbitrary graph still requires the earlier origin tests, including calibration and propagation.

## Reading coordinates from one projection

Use the full graph first to identify the origin $o$, unit $e$, scalar ray and arithmetic. The two orientations are exchanged by a reflection. Fix either one, denoted $i$. The points fixed by every graph symmetry fixing $e$ are precisely the self-adjoint coefficients. The points fixed by every symmetry fixing both $e$ and $i$ are precisely the scalar ray. These [fixed sets](NativeTriangleStabilizer.lean) use transports of the entire comparison graph.

Each scalar has a unique expression $x=a+ib$ in those coefficients. The [trace proof](NativeTriangleComponents.lean) gives $2a=x+x^*$ and $2b=xi^*+ix^*$. For spread $t$ put $t_0=t(o,x)$, $t_1=t(x,e)$, $t_2=t(x,i)$. The actual [measurement equations](NativeTriangleProject.lean#L56) are

$$
t_0\ne 0,\qquad
t_1=\tfrac12+a t_0,\qquad t_2=\tfrac12+b t_0.
$$

Thus either projection gives the same ordered pair.

$$
(a,b)=\left(\frac{t_1-1/2}{t_0},\frac{t_2-1/2}{t_0}\right)
     =\left(\frac{1/2-q_1}{1-q_0},\frac{1/2-q_2}{1-q_0}\right).
$$

Here $q$ is quadrance and $q+t=1$. [TableCoordinates](NativeTriangleRead.lean) uses the diagonal to distinguish the two projections. Halving and division are relations supplied by the recovered arithmetic. Three scalar labels alone do not supply those operations.

[Arithmetic](NativeTriangleLaw.lean) on pairs is componentwise for addition and has product $(ar-bs,as+br)$. The [norm and inverse](NativeTriangleNorm.lean) satisfy $n=xx^*=a^2+b^2$, $n=0$ exactly at $(0,0)$, and $x^{-1}=(a/n,-b/n)$ in coordinates for $x\ne0$. The point representing the inverse works in both multiplication orders. [Reprojection](NativeTriangleFeedback.lean#L61) preserves these coordinates. Reversing orientation corresponds to conjugation.

## Where the assumptions remain

[coordinate_support](NativeTriangleReport.lean#L26) and its version for supported levels identify earlier support together with sweep with coordinate recovery together with contact, coverage and settling. The proof of support in the earlier scheme uses the initial inputs in the level-zero evidence. The [closed drawing](NativeTriangleDual.lean#L35) criterion also retains agreement with a signed kernel. The unrestricted existence and uniqueness of a complex compact dual, completeness of the self-adjoint coefficients and the derivation of these geometric and support conditions from primitive self-reproduction remain open. The results recover operations inside a Lean formalization. They do not derive Lean's formation and inference rules inside that solution.
