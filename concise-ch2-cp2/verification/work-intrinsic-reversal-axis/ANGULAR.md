# Angular readings and the adjoint

Use python3 -B run_angular.py after extraction. The shared imports are
TurnAdjoint and GrowthModel. Sampled is the only new definition. It
encodes finite sums of evaluations with conjugation-fixed weights.
No support size, sign or irredundancy is required.

In a Fld, let S consist of unit directions and suppose a sampled sum
satisfies Angular, the cubic product identity. skew_sample in AngularReadPair
(in namespace Concise.FieldModel.AngularRead) then gives a nonzero
skew factor. For hh the boost is self-adjoint and the compact
generator skew-adjoint. For hhMinus the signs reverse.

AngularReadAdjoint proves the following are equivalent on that sample.

* z dagger is readable by a cubic in z.
* z times z cubed is readable by a cubic.
* One direction has a cubic equality indicator.
* All functions, or equivalently all locally decided predicates, are readable.

The quartic moment argument forces a common fourth power. The second
moment supplies y with different square from x. The ratio y times x dagger
has square minus one, and paired proves the entire support, both operator
signs, signed product and both chart identities. writable_iff quantifies
over samples and is equivalent to a compatible direction map.

constructed_reading has no field argument. six_obstruction disproves a
derivation from sampled angular reproduction alone. Neither general
membership in a solution nor seeing conjugation in an integrand already
supplies a cubic equality indicator. Unique selection of the analytic
spaces and an internal derivation of that indicator remain open.

Replay input ddb843448854cc65d9fd37ab6379df64160c3309b27dd87e491a7898bca67602
121 roots, 10403 proofs, 14333 declarations. Zero axioms, trust level zero.
