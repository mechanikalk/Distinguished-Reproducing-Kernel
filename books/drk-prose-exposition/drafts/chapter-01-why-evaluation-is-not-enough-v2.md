# Chapter 1: Why Evaluation Is Not Enough

## The Modest Faith Of Physics

Physics begins with a modest act of faith: the world is logical.

This does not mean the world is simple. It does not mean the world is arranged for our convenience.
It means something plainer. Events do not occur as an unrelated heap. What happens next is
constrained by what is already the case. The same arrangement, prepared in the same way, should
produce the same kind of result.

This is the root of causality. It is also the root of reproducibility.

Imagine a ball rolling across a smooth table. We mark its position at one instant, then at another,
then at another. At first we have only a list of physical marks. The ball was here, then there,
then farther along. But a list of marks is not yet physics. Physics begins when we ask why those
marks belong together.

If the motion is lawful, the later positions are not arbitrary. They are constrained by rules:
velocity, contact, friction, gravity, and whatever other features of the arrangement matter. The
motion is intelligible because there is a rule-governed passage from one state to another.

Therefore the state alone is never enough. We also need the rule by which states are compared,
continued, and judged to be possible successors of one another.

## Enter The Rule-Object

In elementary mechanics, the rules may be written as equations of motion. In quantum mechanics,
they may appear as operators, amplitudes, or transition laws. In geometry, they may appear as a
metric, a distance, or an inner product.

The question is the same in each language:

What is the object that tells us how possible states are related?

In the Distinguished Reproducing Kernel viewpoint, that object is the kernel.

For now, we do not need the full technical machinery. A kernel is a rule-object. It tells the theory
how one possible state is compared with another, how evaluation is represented, and what structure
must be preserved when the system is carried forward. It is the compendium of rules by which states
become physically legible.

Kernels are not new. In reproducing-kernel Hilbert space theory, one begins with a space of
functions and asks how evaluation at a point can be represented inside that space. If \(H\) is such
a Hilbert space, then the kernel section \(K(\cdot,x)\) represents evaluation at \(x\):

```tex
f(x)=\langle f,K(\cdot,x)\rangle_H.
```

This is powerful. It says evaluation is represented internally. But the direction of thought is
clear:

```text
space of functions -> kernel.
```

The Distinguished Reproducing Kernel reverses the question. It asks whether the kernel itself can
be primary. Instead of beginning with a pre-existing space and asking how evaluation is represented,
we ask whether the rule-object can reproduce itself exactly under the closure operation it induces.

The first image should be concrete. If \(f(x)\), \(g(y)\), and the other entries are state
descriptions placed into the kernel's slots, then the demand is that the kernel relation itself be
preserved:

```tex
K(f(x),g(y),\ldots)\longmapsto K(f(x),g(y),\ldots).
```

This does not mean nothing happens. The states may evolve. New admissible states may appear.
Geometry and measure may be exposed downstream. But the kernel relation by which the theory
compares states is not replaced by another relation. The rule-object survives its own use.

That is the DRK shift. The kernel is no longer merely a representer of evaluation. It is the
rule-object whose exact reproduction makes evaluation physically coherent.

## The Danger Of Projective Drift

Physics often tolerates descriptions that are "the same up to scale." Sometimes this is legitimate.
A ray, a ratio, or a normalized probability may be unchanged when a representative is multiplied by
a scalar. In that case scale truly carries no physical content.

But if the kernel is the physical rule-object, "the same up to scale" is not equivalent to "the
same."

This is where the language must be direct. If the reproduction law returns \(cK\) instead of \(K\),
and if \(K\) is the rule-object, then the rule has changed. This is not scale invariance. It is
"scale variance." The word "normalization" is then used to hide what is absurd under even basic
scrutiny: the object that defines the rules has changed scale under the operation whose job was to
reproduce it.

Write the kernel-induced closure operation as \(T_K\), acting on an admissible state-space
\(\Sigma\). There are two possibilities:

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

Taken literally, the world must shrink or expand its rule-scale with each evaluation. Otherwise one
must insert an external "normalization" after every step. That is not a physical solution. It is a
repair made after the rule has already failed.

If the kernel carries the scale of physical comparison, then changing the kernel scale changes the
measure by which states are counted, the geometry by which states are compared, and the physical
scales by which mass and energy are defined. In such a theory, projective drift requires mass and
energy to change under evaluation. A theory that takes conservation seriously cannot place a hidden
source or sink of scale inside the object that defines its rules.

This is the failure of projective closure as a physical principle. In a merely representational
setting, \(cK\) may be harmless. In a physical fixed-point law, it is not harmless. The theory would
ask us to trust a rule while allowing the rule to change under the act of applying it.

## The Fixed Point Law

This is why the word "distinguished" matters.

A distinguished reproducing kernel is not just any kernel that represents evaluation. It is the
rule-object that passes its own reproduction test. It does not return a drifting multiple of itself.
It returns itself:

```tex
T_K(\Sigma)=K.
```

This compact expression is the doorway, not the whole theory. It says that the rules of the world,
if they are truly part of the world, must themselves be reproducible.

There is one important precision. Exact closure does not mean the whole closed state is nothing but
the kernel. The full Fixed Point Law is richer. It says that the kernel is preserved inside a
larger closed state:

```tex
T_K(\Sigma)=(K,\Sigma'),\qquad K\subsetneq\Sigma'.
```

Here \(K\) is the maintained rule-object. The state \(\Sigma'\) is the richer closed state in which
that rule-object lives. The kernel is preserved, but it does not exhaust the world. The world
contains states, realizations, measures, geometry, and later physical structures. The first demand
is that the rule-object responsible for making those structures coherent is not lost, rescaled, or
quietly replaced by its own action.

The Fixed Point Law does not say that every possible rule is equally good. It says the opposite. A
valid rule for a logical world must pass through its own reproduction test. It must generate
admissible states while preserving the kernel that constrains them.

If it returns only a drifting multiple of itself, it has not reproduced itself. If it fails to
preserve the kernel at all, it has lost the rule-object by which its own evolution is to be judged.

This is the first step of the theory. A logical world cannot merely contain events. It must preserve
the rule by which those events belong to one world rather than another.

The rolling ball already shows the point. A list of positions is not physics. A rule that relates
positions is closer. A rule that can reproduce itself exactly is the first candidate for a physical
law that belongs inside the world it governs.

