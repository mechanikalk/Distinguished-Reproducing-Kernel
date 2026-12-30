# Referee report on round 4, §4 through the appendices

**Verdict — minor revision.** I found no mathematical error in the midpoint criterion, determinant and residue formulas, separation estimate, band closure, or unitary equivalence under the stated hypotheses. The distinction in §4 between the recovered plane and the chosen comparison matters and should stay. Appendix A agrees with the cited companion source (digest 41d218bf0203). I did not audit Lean or run builds.

## Highest priorities

1. **Make the boundary phase explicit in §8.1 (1268–1303).** The proposition correctly uses positive lengths. To connect it to §4, put $c_0=1$, $c_j=\prod_{k\le j}p_k/a_k$, and $Y_j=c_jx_j$. Then $(D_aY)_j=c_j(D_px)_j$. This unitary change preserves both Dirichlet conditions and midpoint weights. For one period, $Y_m=iY_0$ corresponds to $x_m=i\overline{c_m}x_0$. The distinction is observable. For $p=1+i$, imposing $x_1=ix_0$ directly gives $|i-\bar p|^2=5$, while the trace is $z+3$.

2. **Apply the new estimates directly to the comparison in §7.3 or §8.3.** Write $Q_-,Q_+$ for the lower and upper products bounding $\rho^2$. For $y>0$ the multiplier identity immediately gives
   \[
   (\sqrt{Q_-}-1/\sqrt{Q_-})^2
   \le \frac{1+\Delta}{\Delta}G_P(w)
   \le (\sqrt{Q_+}+1/\sqrt{Q_+})^2.
   \]
   Thus for prime lists at fixed nonreal $w\in\mathbb C$, the criterion in §3.3 also characterizes $(2m)^{-1}\log G_P(w)\to\log B$, since $\Delta/(1+\Delta)$ lies between $1/2$ and $1$. The lower product loses its dependence on the lengths at $y=0$. This explains why §7 needs the second current.

   The alternating minimizer concerns $\tau_P/R$. The extra factor can reverse the ordering for $G_P$. In the opening example put $t=\sqrt{10}$ and $z=t-1$. The norm lists $(2,2)$ and $(2,5)$ give traces $10+4t$ and $13+7t$, so $G_{(2,5)}-G_{(2,2)}=(87+6t)/11>0$.

## Smaller clarifications

Use “finite saturated chain of nonzero ideals” in §4.2. Define $v=(M_P)_{12}$ outside the proof of the midpoint test, since it recurs through §8. In §8.3 specify prime lists when invoking the open bands and dyadic approximation. The comparisons in §8.2 agree with [Xue et al., Supplement I](https://arxiv.org/pdf/2109.14628#page=7) and [Han, §3.2](https://arxiv.org/pdf/1704.04603#page=8). The latter is an analogy in proof technique.
