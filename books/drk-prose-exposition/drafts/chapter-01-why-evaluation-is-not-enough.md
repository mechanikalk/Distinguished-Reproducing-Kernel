# Chapter 1: Why Evaluation Is Not Enough

Physics begins with a modest act of faith.

Not faith in a particular equation, and not faith in a particular picture of matter, space, or time.
The deeper faith is that the world is logical. By this we mean something plain: events do not occur
as an unrelated heap. What happens next is constrained by what is already the case. The same
arrangement, prepared in the same way, should produce the same kind of result.

This is the ordinary root of causality. It is also the root of reproducibility. A world can be
studied by physics only if there is something stable enough to be found again.

Imagine a ball rolling across a smooth table. We mark its position at one instant, then at another,
then at another. At first we have only a list of marks. The ball was here, then there, then farther
along. But a list of marks is not yet physics. Physics begins when we ask why those marks belong
together.

If the motion is lawful, then the later marks are not arbitrary. They are constrained by rules.
The ball has a position, a velocity, perhaps a spin. The table exerts a contact force. Friction may
slow the ball. Gravity holds it against the surface. These details may be simple or complicated,
but the important point is this: the motion is intelligible because there is a rule-governed passage
from one state to another.

The state alone is therefore not enough. We also need the rule by which states are compared,
continued, and judged to be possible successors of one another.

In elementary mechanics the rules may be written as equations of motion. In quantum mechanics
they may be written as operators, amplitudes, or transition laws. In geometry they may appear as a
metric, a distance, or an inner product. In each case, the same question returns in a different
costume:

What is the object that tells us how possible states are related?

In the Distinguished Reproducing Kernel viewpoint, that object is the kernel.

For the moment we should not burden the word with too much technical machinery. A kernel is a
rule-object. It tells the theory how to compare one possible state with another, how evaluation is
represented, and which structure is preserved when the system is carried forward. It is not merely
one more state among states. It is the compendium of the rules by which states become physically
legible.

Kernels are not new. They are standard objects in mathematics and physics. In the familiar theory
of reproducing-kernel Hilbert spaces, one begins with a space of functions and asks how evaluation
at a point can be represented inside that space. If \(H\) is such a Hilbert space, then the kernel
section \(K(\cdot,x)\) represents evaluation at \(x\):

```tex
f(x)=\langle f,K(\cdot,x)\rangle_H.
```

This is a beautiful idea. It says that evaluating a function at a point is not an external act. It
can be represented internally by taking an inner product with a special object associated to that
point.

But notice the direction of thought. In the usual reproducing-kernel Hilbert-space picture, we
start with a set, a Hilbert space of functions, and a rule of evaluation. The kernel appears as the
representer of that evaluation. The direction is:

```text
space of functions -> kernel.
```

The Distinguished Reproducing Kernel reverses the question. It asks whether the kernel itself can
be primary. Instead of beginning with a pre-given space and asking how evaluation is represented,
we ask whether the rule-object can reproduce itself exactly under the closure law that it induces.
The direction is better written not as a slogan about producing a space, but as a statement about
the kernel relation itself being preserved. If \(f(x)\), \(g(y)\), and the other entries represent
state-descriptions placed into the kernel's slots, then the first demand has the form

```tex
K(f(x),g(y),\ldots)\longmapsto K(f(x),g(y),\ldots).
```

This does not mean nothing happens to the system. The state-descriptions may be carried to new
admissible states. Geometry and measure may be exposed downstream. But the kernel-relation by
which the theory compares those states is not replaced by a different relation. The rule-object
survives its own use.

This reversal is small in grammar and large in meaning. The kernel is no longer merely the
representer of evaluation. It is the thing whose exact reproduction makes evaluation physically
coherent.

If the kernel is only a representational device, then many freedoms are harmless. A rescaling may
not matter. A change of normalization may be absorbed. Two descriptions that differ by a nonzero
factor may be treated as equivalent because they give the same normalized predictions.

Physics often works this way. In quantum mechanics, for example, one frequently treats rays rather
than raw vectors as primary. Multiplying a state vector by a nonzero scalar does not change the
physical ray. In that setting, "the same up to scale" is often good enough.

But suppose we are no longer speaking only about a representation. Suppose the kernel is the
physical rule-object itself. Suppose the law is not merely used to compute predictions after a
normalization convention has been chosen, but is instead the condition by which the system remains
self-consistent.

Then "the same up to scale" is not equivalent to "the same."

This is the point at which the language of physics often becomes too polite. We say "scale
invariance" when scale truly carries no physical content. That is legitimate. A ray, a ratio, or a
normalized probability may be unchanged by multiplying a representative by a scalar.

Projective closure of the kernel is not that. If the reproduction law returns \(cK\) instead of
\(K\), and if \(K\) is the physical rule-object, then the rule has changed. This is not scale
invariance. It is "scale variance." The word "normalization" is then used to hide what is absurd
under even basic scrutiny: the rule-object has changed scale under the operation whose job was to
reproduce it.

Write the closure or reproduction operation schematically as \(T_K\). It is the operation induced
by the kernel, applied to an admissible configuration or state-space \(\Sigma\). There are two
possibilities:

```tex
T_K(\Sigma)=cK
```

or

```tex
T_K(\Sigma)=K.
```

The first returns the kernel only up to a scalar factor. The second returns the kernel exactly.

If \(T_K(\Sigma)=cK\), apply the law again. The result is \(c^2K\). Apply it \(n\) times. The
result is \(c^nK\). Unless \(c=1\), the rule-object changes scale under repeated reproduction.

Taken literally, the world must shrink or expand its rule-scale with each reproduction. Otherwise
one must insert an external "normalization" after every step. But that is not a physical solution.
It is an accounting device. If the kernel carries the scale of physical comparison, then changing
the scale of the kernel changes the measure by which states are counted, the geometry by which
states are compared, and the physical scales by which mass and energy are defined. In such a
theory, projective drift requires mass and energy to change under evaluation. A theory that takes
conservation seriously cannot place a hidden source or sink of scale inside the object that defines
its rules.

This is the failure of projective closure as a physical principle. In a merely representational
setting, \(cK\) may be harmless. In a physical fixed-point law, it is not harmless. The theory would
ask us to trust a rule while allowing the rule to change under the act of applying it.

This is why the word "distinguished" matters. A distinguished reproducing kernel is not just any
kernel that represents evaluation. It is the kernel selected by exact self-reproduction. It is the
rule-object that survives the operation it itself induces.

Now return to the rolling ball. A state of the ball may include position, velocity, spin, and other
quantities. A valid evolution takes one admissible state and produces another. But if the rules of
motion are themselves part of the physical description, then a valid evolution must preserve more
than a sequence of ball-states. It must preserve the rule-structure that makes those states a lawful
sequence.

In this first, informal sense, the kernel is the thing that must come along unchanged if the world is
to remain logical.

We can say the same thing in the language of states. Let \(\Sigma\) stand for an admissible family
of possible states. To apply the kernel law to \(\Sigma\) is not to throw those states into an
unconstrained machine and see what comes out. It is to close or evolve them under the comparisons,
normalizations, and admissibility conditions carried by \(K\). The output is a new closed state, but
it is not valid merely because it is new. It is valid only if it remains constrained by the same
rule-object that made the input meaningful.

This is the sense in which \(T_K(\Sigma)\) should be read at the beginning: the kernel-induced
operation applied to a state-space. It produces a closed result only under the discipline of the
kernel. If that result no longer preserves the kernel, then the operation has not reproduced the
rules of its own use.

There is one more refinement, and it is important. Exact closure does not mean that the whole
closed state is nothing but the kernel. The full fixed-point-law formulation is richer. It says that
the kernel is preserved inside a closed state that contains more than the kernel alone:

```tex
T_K(\Sigma)=(K,\Sigma'),\qquad K\subsetneq\Sigma'.
```

Here \(K\) is the maintained rule-object, while \(\Sigma'\) is the richer closed state in which that
rule-object lives. The kernel is preserved, but it does not exhaust the world. The world contains
states, realizations, measures, geometry, and later physical structures. The first demand is simply
that the rule-object responsible for making those structures coherent is not lost, rescaled, or
quietly replaced by its own action.

This is the beginning of the Fixed Point Law.

The law does not say that every possible rule is equally good. It says almost the opposite. A valid
rule for a logical world must be able to pass through its own reproduction test. It must generate
admissible states while preserving the kernel that constrains them. If it returns only a drifting
multiple of itself, then it has not reproduced itself exactly. If it fails to preserve the kernel at
all, then the system has lost the rule-object by which its own evolution is to be judged.

Thus the first step of the theory is not a complicated equation. It is a demand for self-consistency:

```tex
T_K=K.
```

This compact expression should not yet be read as the whole theory. It is the doorway. It says that
the rules of the world, if they are truly part of the world, must themselves be reproducible. A
logical world cannot merely contain events. It must preserve the rule by which events belong to one
world rather than another.

In the chapters that follow, this demand becomes less philosophical and more mathematical. Exact
reproduction will reject projective drift. Scalar obstruction will force normalization to be internal
rather than freely chosen. Boundary contact structure and global rigidity will narrow the possible
geometries. Eventually the admissible branch will no longer be arbitrary.

But the first idea is already visible in the rolling ball. A list of positions is not physics. A rule
that relates positions is closer. A rule that can reproduce itself exactly is the first candidate for
a physical law that belongs inside the world it governs.
