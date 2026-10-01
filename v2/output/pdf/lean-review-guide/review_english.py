"""One English reading for every displayed row of the review's logical statements.

The rows retain their original order and shared quantifier scope. A continuation
is translated as a continuation, rather than turned into an independent claim.
"""
import re


def logic_rows(formula):
    outer = re.match(r'\s*\\begin\{(gathered|aligned)\}', formula)
    if not outer:
        raise ValueError('Expected a gathered or aligned logical statement')
    env = outer.group(1)
    s = formula[outer.end():].strip()
    suffix = r'\end{' + env + '}'
    if not s.endswith(suffix):
        raise ValueError('Unbalanced outer environment')
    s = s[:-len(suffix)].strip()
    rows, start, i, stack, braces = [], 0, 0, [], 0
    while i < len(s):
        match = re.match(r'\\(begin|end)\{([^{}]+)\}', s[i:])
        if match:
            kind, name = match.groups()
            if kind == 'begin':
                stack.append(name)
            elif not stack or stack.pop() != name:
                raise ValueError('Unbalanced nested environment')
            i += match.end()
            continue
        if s.startswith('\\\\', i):
            if not stack and braces == 0:
                rows.append(s[start:i].strip())
                start = i + 2
            i += 2
            continue
        if s[i] == '\\' and i + 1 < len(s) and s[i + 1] in '{}':
            i += 2
            continue
        if s[i] == '{':
            braces += 1
        elif s[i] == '}':
            braces -= 1
        i += 1
    rows.append(s[start:].strip())
    if env == 'aligned':
        rows = [r.replace('&', '') for r in rows]
    return [r.replace(r'\hfill{}', '').strip() for r in rows]


ENGLISH = {
1: [
    r"The maintained kernel is nonzero.",
    r"An exact kernel return from $\Sigma$ to $\Sigma'$ means that the action returns the same maintained $K$ together with $\Sigma'$. The successor is not required to equal the input; it is not required to differ either.",
    r"For every state $\Sigma$, the action is well-defined at $\Sigma$ exactly when it returns some kernel $K'$ together with some successor state $\Sigma'$.",
],
2: [
    r"At least one whole state is admitted.",
    r"Every admitted state properly carries the maintained kernel inside it.",
    r"Every admitted state has an admitted predecessor related to it by the exact return defined in Step 01.",
    r"Every admitted state has a successor under that same exact return, and that successor is admitted again.",
],
3: [
    r"A transition is an exact kernel return whose input and successor are both admitted. This names the event already used in Step 02.",
    r"If the action at a state returns a kernel different from the maintained kernel, that state cannot make an admitted reproductive transition to any successor.",
    r"If an admitted state returns the maintained kernel and a successor $\Sigma'$, it reproduces exactly when that successor is admitted.",
    r"The two proposed successors of one fixed input are equal because the action is a function. This does not equate either successor with the input, nor two successive states in a history.",
],
4: [
    r"A state is admitted exactly when it is the successor of an admitted state. This uses the same admission predicate as Step 02 and does not require the successor to equal its predecessor.",
    r"Starting from any admitted state, every natural-number stage is admitted, and the action returns the maintained kernel together with the next actual state.",
    r"For any admitted state and any two finite lengths, there is a transition history of the first length ending there and a transition history of the second length starting there.",
],
5: [
    r"A direction $v$ is an admitted variation at $\Sigma$ exactly when $\Sigma$ is admitted and there is a curve through $\Sigma$ with derivative $v$ at parameter zero, satisfying the next line as well.",
    r"The same curve is admitted for parameters sufficiently near zero. This completes the definition.",
    r"At every admitted state, the actual successor has derivative $aI+bQ$. This follows from its verified local output formula; differentiability is not supplied separately.",
    r"Transport starts as the identity. Each step composes the derivative at the current state with the preceding transport.",
    r"Every admitted variation remains an admitted variation at every later state when transported by this derivative recursion.",
],
6: [
    r"At every state, the response of the returned pair consists exactly of a zero kernel-component response paired with a response of the produced-state map.",
    r"For any initial admitted variation and any stage, the following two conclusions hold.",
    r"The next transported direction occurs in the returned pair with zero kernel component, and it is an admitted variation at the successor state.",
],
7: [
    r"If the returned kernel component is constantly the maintained kernel in a neighborhood, its derivative there is zero.",
    r"Define $H_n$ as the contribution of the horizontal derivative to the joint return, and $P_n$ as the contribution of the phase derivative, both along the same transported variation.",
    r"At every stage those two contributions sum to zero. The phase contribution is nonzero exactly when the horizontal contribution is nonzero.",
],
8: [
    r"An output is stable at a state exactly when every allowed presentation at that state converges to that output.",
    r"Two stable outputs for the same input are equal under the listed limit-uniqueness assumptions. This compares output descriptions, not input and successor.",
    r"The presentations realize the action exactly when, for every state and output pair, being an actual output is equivalent to being a stable output.",
],
9: [
    r"If the scalar kernel is nonzero at some pair of evaluation points, there is a nonzero kernel section satisfying all the following properties.",
    r"Rotating that section by the phase $e^{it}$ gives derivative $iK(\cdot,w)$ at zero, and this derivative is nonzero.",
    r"The real span of that phase derivative has dimension one. This completes the properties of the section whose existence was asserted above.",
],
10: [
    r"Construct the Hilbert space from the positive maintained kernel. A section centered at $z$, evaluated at $w$, is exactly the value $K(w,z)$ of that same kernel.",
    r"Comparing the two sections by their Hilbert-space inner product gives exactly the maintained kernel value $K(z,w)$.",
    r"There is a Hilbert basis for which every maintained kernel value equals the displayed integral of section--basis pairings against counting measure.",
    r"For the displayed two-by-two matrix, no pair of real diagonal weights makes multiplication by the weighted matrix reproduce the original matrix.",
],
11: [
    r"Define kernel convolution using the fixed measure: at $(z,w)$, integrate the product of the two kernel values through the intermediate point $x$.",
    r"Scaling the kernel by $c$ scales its convolution with itself by $c^2$.",
    r"Suppose both the original kernel and its scaled version reproduce under this same measure, with the additional conditions on the next line.",
    r"If the scale is nonzero and the original kernel has a nonzero value, then that scale must equal one.",
],
12: [
    r"The operator returns the kernel exactly when the inner product of every pair of transformed kernel sections equals the original kernel value.",
    r"For every operator in the stated class, exact kernel return is equivalent to its adjoint followed by the operator being the identity. The operator itself need not be the identity.",
    r"An operator that returns the kernel therefore preserves the inner product of every pair of vectors in the Hilbert space.",
],
13: [
    r"Suppose the flow starts at the identity and, on each vector $v$, has derivative $Qv$ at parameter zero.",
    r"If that same flow also returns the kernel for parameters near zero, then the adjoint of its generator is the negative of the generator.",
],
14: [
    r"For the two-term return $T=aI+bQ$, the Gram operator is $a^2I-b^2Q^2$, using the skew-adjointness assumption above.",
    r"If this return reproduces the kernel and $b$ is nonzero, the square of the generator equals the displayed real scalar times the identity.",
    r"Suppose in addition that the generator acts nontrivially on at least one vector; then the next conclusion follows.",
    r"There is a positive frequency for which the generator squares to minus that frequency squared times the identity, and the return coefficients satisfy the displayed ellipse equation.",
],
15: [
    r"Divide the generator by its positive frequency to obtain $J$. Then $J$ squares to minus the identity, and the real algebra generated by $Q$ is isomorphic to the complex numbers.",
    r"That generated algebra has real dimension two.",
    r"At every real time, the exponential of the generator equals the cosine multiple of the identity plus the sine multiple of $J$.",
    r"At half a period the exponential is minus the identity; at a full period it is the identity.",
],
16: [
    r"At stage $n$, call the transported variation $w_n$. The supplied response identification equates its horizontal derivative with $Q_{\Sigma_n}u_{\Sigma_n}$, and its phase contribution is nonzero.",
    r"With all the listed inputs, every stage has the exact output $(K,\Sigma_{n+1})$, and that same output is analytically stable; the following lines give further conclusions at that stage.",
    r"The next transported response occurs in the returned pair and is itself an admitted variation at the successor state.",
    r"Transport preserves the initial norm, the horizontal and phase contributions balance, and the scalar conclusions of Step 15 hold for the current generator and return coefficients.",
],
17: [
    r"The branch data alone give the exact maintained-kernel output at every state of the actual orbit.",
    r"The branch data together with the realization bridge give analytic stability of that output.",
    r"The branch data, differentiability, and an admitted variation give the retained response through successive actual states.",
    r"The branch data, differentiability, and local metric preservation make derivative transport preserve the initial norm.",
    r"The branch data, differentiability, the differentiated joint formula, and an admitted variation make the two return contributions balance.",
    r"The branch, Gram identification, joint formula, differentiability, preserving flow, nonzero identified response, admitted variation, and nonzero coefficient $b$ together give the scalar conclusions along the orbit. Each plus sign joins hypotheses; it is not numerical addition.",
],
18: [
    r"C7 for this particular response and absorber means exactly that the admitted response space equals the absorber.",
    r"Suppose the absorber is contained in the admitted response and the displayed inverse-polynomial identity holds for every vector, together with the condition on the next line.",
    r"If the return sends every admitted response into that absorber, then the two spaces are equal.",
],
19: [
    r"Define the defect at an evaluation pair as the transformed section pairing minus the original kernel value.",
    r"Exact kernel return gives the displayed inverse-polynomial identity for every vector, under the two-term and skewness assumptions above.",
    r"If the admitted response and absorber differ, then some evaluation pair has a nonzero kernel defect, under the same containment assumptions.",
    r"Consequently, if every evaluated defect is zero, the admitted response and absorber must be equal.",
],
20: [
    r"At every stage of the actual orbit and every evaluation pair, the return has zero kernel defect.",
    r"If the scalar conclusions and the return-into-absorber condition hold at every stage, then the admitted response equals its absorber at every stage.",
    r"At every stage the next transported direction is admitted at the next actual state, with all stages following the same update rule.",
],
21: [
    r"If the generator preserves the admitted response subspace, the two-term return preserves it too.",
    r"Choose the absorber to be the actual image of the admitted response under the return.",
    r"Skew-adjointness, exact kernel return, and invariance under the generator then imply that the admitted response, its returned image, and this absorber are all equal.",
],
22: [
    r"A subspace is single-channel exactly when it contains no pair of linearly independent vectors over the specified complex scalar field.",
    r"Under the inputs listed above, the returned image is single-channel exactly when the admitted response equals the specified nonzero single-channel absorber.",
],
23: [
    r"For the absorber generated by $u$ under the complex action induced by $Q$, C7 means that every admitted response can be obtained by applying some element of the generated real algebra to $u$.",
    r"If C7 holds for this absorber and $u$ is nonzero, the admitted response has complex dimension one for that induced action.",
    r"If the same complex dimension is also $n-1$, then $n$ must be two.",
],
24: [
    r"In the centered two-complex-dimensional model specified above, every complex multiple of a horizontal vector is a real linear combination of the seed $u$ and its image under $Q$.",
    r"In the three-complex-dimensional comparison, the extra coordinate direction is horizontal, and its remainder after removing the seed line is the whole extra direction.",
    r"Every nonzero complex multiple of that extra direction still has a nonzero remainder outside the seed line.",
],
25: [
    r"Define the reverse return by changing the sign of the generator term. Composing it with the original return in either order gives the identity.",
    r"With exact kernel return and a skew-adjoint generator, the two-term return is onto and preserves distances.",
    r"Every Cauchy sequence has a limit in the complete space, and its transformed sequence converges to the transformed limit.",
    r"If a nonzero vector is an eigenvector with eigenvalue $ir$, its real frequency is either the positive return frequency or its negative, under the scalar conclusions above.",
],
26: [
    r"For every pair of points in the source space, its distance is read from the four displayed kernel values by the function $r$.",
    r"Use the same distance-readout relation in the target space, and suppose the point map preserves every pairwise kernel value exactly.",
    r"Then that point map preserves distances. This concludes the implication begun by the preceding two lines.",
    r"Suppose also that the source is complete, the target is connected, and the map is a local homeomorphism, with the other inputs above retained.",
    r"Then the map is onto and is a covering map.",
],
27: [
    r"If the scalar conclusions hold and the action returns $(K,T\widetilde\Sigma)$ at nearby states $\widetilde\Sigma$, then the successor map has derivative $T$ and locally preserves the metric.",
    r"Suppose the scalar conclusions and branch data hold, and every admitted state has the actual output $(K,T\Sigma)$.",
    r"Then the produced-state map, restricted to the states satisfying the existing admission predicate, is onto those states and is a covering map.",
    r"If the presentations realize the action and $(K,T\Sigma)$ is a stable output at $\Sigma$, then it is the actual output there.",
],
28: [
    r"The coordinate isometry induces a reversible map of the ball onto itself, acting by $z\mapsto Uz$.",
    r"Applying that map to both evaluation points preserves every value of the canonical kernel.",
    r"Applying the map to the second kernel argument is equivalent to applying its inverse to the first argument, in the displayed positions.",
    r"The ball map is a covering, and its CH$^2$ specialization preserves the stated CH$^2$ distance readout.",
    r"Every finite composition of the corresponding successive ball maps is also a covering.",
],
29: [
    r"A boundary vector is central exactly when its horizontal component is zero; its real vertical component is unrestricted.",
    r"Every unitary horizontal rotation preserves the bracket: rotating first and then taking the bracket equals taking the bracket first and then rotating.",
    r"Every such unitary rotation fixes every vector on the real vertical axis.",
    r"Even when the horizontal space has complex dimension two, the complete center remains exactly one real vertical axis.",
],
30: [
    r"For every natural number $n$, the displayed normalized radial integral equals one.",
    r"For every $n$ and cutoff $a$ between zero and one, the singular radial integral equals the displayed finite expression.",
    r"For every $n$, that power expression tends to positive infinity as the radius parameter tends to infinity.",
],
31: [
    r"For every real target value, exactly one vector on the Riesz normal line has that value under the readout.",
    r"For every vector, subtracting its normal-line correction leaves a remainder that the readout evaluates to zero.",
    r"If the normal line lies in the admitted response and the correction preserves the full norm of every admitted response, then the admitted response is exactly that line.",
],
32: [
    r"If the real algebra has dimension two, is generated by $Q$, and its exponential has a positive period, then it is isomorphic to the complex numbers, within the setting specified above.",
    r"With that induced complex action, if a nonzero vector generates every response under the algebra action, the response space has complex dimension one.",
],
33: [
    r"An admitted variation satisfies the differentiated constraint at every future stage after transport.",
    r"If some future stage detects a nonzero constraint value on the transported direction, that direction was not an admitted variation.",
    r"With the additional idempotence hypothesis (applying the update twice equals applying it once), the predicate-based closure of 04.1 is equivalent to every admitted state being fixed. The admission predicate is unchanged. Exact kernel return alone does not supply idempotence.",
],
34: [
    r"The necessity target says that every realization satisfying the datum satisfies all seven requirements, C1 through C7.",
    r"The selection target says that every realization satisfying the datum has the specified intrinsic CH$^2$ geometry.",
    r"The existence target says that at least one realization both satisfies the datum and has that geometry.",
],
35: [
    r"Take the tangent matrix associated with a complex two-vector, and the stabilizer matrix associated with an anti-Hermitian two-by-two matrix; the final diagonal entry enforces trace zero.",
    r"For any two tangent vectors, their matrix commutator is the stabilizer matrix determined by the displayed difference of outer products.",
    r"Commuting a stabilizer with a tangent generator gives the stated action on the tangent vector; commuting two stabilizers gives the stabilizer of their own commutator.",
    r"The four real tangent generators generate the whole real Lie algebra su(2,1), whose real dimension is eight.",
    r"The displayed combination of tangent commutators defines $Z$, and commuting $Z$ with any tangent generator multiplies its tangent vector by $i$.",
    r"The action of $Z$ on the tangent squares to minus the identity, and at every real time its exponential is the displayed Euler rotation.",
],
36: [
    r"Reading the internal kernel of any admitted state gives the maintained kernel.",
    r"A map preserves the internal kernel's comparisons exactly when it preserves the maintained kernel's comparisons. Symmetry inheritance is a conclusion.",
    r"At every actual successor stage, the internal kernel is still $K$ and has exactly the same comparison symmetries. The whole state need not be fixed.",
    r"A bijective symmetry of the internal kernel transports its sections by composing with the inverse point map. The section itself can change.",
    r"When the state's geometric metric is read from this same kernel, a kernel symmetry preserves that metric and is an isometry.",
],
37: [
    r"At every actual recursive stage, evaluating the same maintained kernel on any two returned admitted states gives exactly its original value on those states. No scalar multiple replaces the kernel.",
    r"Every iterate of the same successor preserves distances on the admitted states and maps onto that same domain. Predecessors supply onto-ness.",
    r"Under the full whole-state metric readout stated above, two admitted states with identical kernel sections are equal. This does not say that a state and its successor have identical sections.",
    r"Define the measure by weighting the metric's Hausdorff measure with the fixed function of the same kernel diagonal. The exponent and weight stay fixed at every return.",
    r"At every iterate and for every measurable set, the set and its inverse image under that iterate have equal measure. This is the derived measure-preservation statement.",
    r"At every stage, the internal kernel is still the maintained kernel, and the actual action returns it together with the next admitted whole state. The whole state may change.",
    r"With the nonzero conditions and integrability stated above, if the kernel reproduces under the original measure and its scalar multiple reproduces under the transported measure, that scalar must be one.",
],
}


def attach_english(cards):
    if set(ENGLISH) != set(range(1, len(cards) + 1)):
        raise ValueError('English coverage does not match review steps')
    for step, card in enumerate(cards, 1):
        rows = logic_rows(card['fol'])
        readings = ENGLISH[step]
        if len(rows) != len(readings):
            raise ValueError(f'Step {step}: {len(rows)} logic rows, {len(readings)} readings')
        card['logic_lines'] = [dict(label=f'{step:02d}.{i}', math=m, english=e)
                               for i, (m, e) in enumerate(zip(rows, readings), 1)]
