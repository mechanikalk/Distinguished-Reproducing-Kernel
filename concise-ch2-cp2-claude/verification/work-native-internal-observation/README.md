# Recovering arithmetic from the whole comparison table

[Reflects.arithmetic](NativeSightReadout.lean#L65) takes one mathematical hypothesis, `Reflects K`. It recovers two projective measurement graphs without supplied marks. Either complete graph gives scalar arithmetic and a reconstruction agreeing with K at every cell. [The derivation](internal-observation.md) explains the exact rule and its scope.

| Question | Lean source |
| --- | --- |
| What is being required of a comparison table? | [Observations](NativeSightTests.lean), [replies](NativeSightResponse.lean), [scan](NativeSightScan.lean) |
| Where do separation, exchange and column readings enter? | [Joint readings](NativeSightJoint.lean), [exchange](NativeSightExchange.lean), [column](NativeSightColumn.lean), [site](NativeSightSite.lean) |
| Why can we omit input marks? | [Forward implication](NativeSightForward.lean), [changing marks](NativeSightChange.lean), [equivalence](NativeSightReverse.lean#L82) |
| Which propositions are reproduced? | [Closure](NativeSightClose.lean), [arithmetic](NativeSightReadout.lean) |
| What else is needed for membership? | [Symmetry](NativeSightTwin.lean), [source intersections](NativeSightLimit.lean), [support](NativeSightSupport.lean) |
| Which theorems reach each accepted level? | [Report](NativeSightReport.lean), [entry point](NativeSightBook.lean), [full local theorem index](theorems.json) |

## Verification

Use the pinned compiler and the separate [preceding development](../work-native-pencil-measure/README.md). In this directory run

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The final command recompiles the 18 local mathematical modules in a temporary directory and repeats both collectors, including seven kernel replays. Earlier artifacts are checked by hash and reused. Each replay starts with zero declarations, zero imports and trust level zero. See the [kernel driver](KernelReplay.lean), [dependency checks](check_boundary.py) and [scope record](foundation-progress.json).

The 116 explicitly named theorems have 10,195 transitive declarations in total. All 170 declarations owned by this extension have empty axiom lists. There are no Mathlib or Drk imports. Of the 116 theorems, 101 have no dependency on Lean's natural numbers. Of those, 96 also avoid the audited coverage and settling conditions. The 15 using natural numbers relate to proof levels and reports. There are 56 whose dependencies omit all of Bool, Nat, Int and List. These counts concern this extension. The logic of the kernel and the premises of implications remain in force.
