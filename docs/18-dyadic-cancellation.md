# Cancellation over a block of square intervals

Put $x_n=n^2+n+1/2$, $T_n=n+2$ and write
$$
 C_n(V)=\sum_{0<\Im\rho\le V}m_\rho\cos(\Im\rho\log x_n),\qquad
 A_n(t)=C_n(tT_n)/T_n.
$$
Here $\rho$ ranges over distinct zeta zeros and $m_\rho$ is the analytic order. All estimates below on these sums use the actual ordinates and require no RH assumption. Applying them to primes requires a further identity.

## Uniformity in the cutoff

[DyadicCancellation.lean](../LegendreConjecture/DyadicCancellation.lean) proves two bounds for sufficiently large $N$.

* For each fixed $0<\delta\le1$, at most $O_\delta(\log^4 N)$ integers $n\in[N,2N)$ admit **any** real $V\in[0,32N]$ with $|C_n(V)|\ge\delta N$. In particular, the exceptional cutoff set of the [original criterion](09-one-sided-zeros.md) is empty outside $O(\log^4 N)$ anchors.
* There is one set of at most $O(\log^8 N)$ exceptional anchors outside which $|A_n(t)|\le1/\log N$ simultaneously for all $0\le t\le2\pi$.

The second assertion uses a finite inequality with $\delta=1/\log N$. Substituting a varying tolerance into a bound with an unspecified dependence on $\delta$ would not justify it.

### Counting zeros

[ZetaUnitCount.lean](../LegendreConjecture/ZetaUnitCount.lean) proves that the total multiplicity of positive-imaginary zeros with $|\Im\rho-u|\le1$ is $O(\log(|u|+10))$. To avoid the pole at one, use
$$
 F(s)=1+\sum_{k\ge0}\left((2k+1)^{-s}-2(2k+2)^{-s}+(2k+3)^{-s}\right).
$$
Each second difference is bounded by $(1+|s|)^2(k+1)^{-3/2}$ for $\Re s\ge-1/2$. In the upper right quadrant, analytic continuation gives $F(s)=2(1-2^{1-s})\zeta(s)$. The multiplier can only increase the zero count there. At the center $4+iu$ the modulus of $F$ is at least $1/2$. [Jensen's formula](../LegendreConjecture/JensenZeros.lean) with radii $17/4$ and $13/3$ gives the asserted bound.

### Counting anchors

Take $B\ge1$ bounding the multiplicity in each unit band up to height $32N$. The preceding proof allows $B=A\log N$ with $A$ absolute. For a fixed cutoff, consider the same cosine sum as a function of $y=\log x$. Its [integrated square](../LegendreConjecture/CosineEnergy.lean) on a length-four interval is at most $160B$ times its total multiplicity, which is at most $33NB$.

The [logarithms of the centers](../LegendreConjecture/LogAnchorSpacing.lean) are separated by at least $1/(4N)$. A value of absolute size $\delta N/2$ or greater stays above or at $\delta N/4$ in absolute value on a right interval of width $\delta/(8192NB)$ by the frequency and mass bounds. These intervals are disjoint. [Summing their energy](../LegendreConjecture/CosinePeakCount.lean) gives at most $10^9(B/\delta)^3$ such samples.

When $4B\le\delta N$, round the witness height down to a [grid](../LegendreConjecture/CutoffGrid.lean) of mesh $\delta N/(4B)$. The change costs at most $\delta N/2$, including boundary ordinates. At most $129B/\delta$ grid points suffice. Thus the exceptional count is at most $129000000000(B/\delta)^4$.

## From zero sums to square intervals

For a smooth, even bump $\eta$ with $\eta(0)=1$, $0\le\eta\le1$ and $\eta(v)=0$ for $|v|\ge1$, let $P_n(t)$ denote the [prime signal](09-one-sided-zeros.md#1-a-local-explicit-formula-for-sharp-cutoffs). Define $R_n=1-P_n-2A_n$ on the full window. Let $D_n$ be the smooth discrepancy, namely the pole contribution minus the trivial-zero contribution, the prime signal and the paired cosine integrals. The latter [sum absolutely](../LegendreConjecture/PairedZero.lean).

[ExplicitFormulaError.lean](../LegendreConjecture/ExplicitFormulaError.lean) proves, for $n\ge4$, $0\le t\le2\pi$ and $0\le w\le\min(1,2t)$,
$$
 w|R_n(t)-D_n(t)|\le K_\eta\frac{\log(tT_n+10)}{T_n}+\frac{2t}{n^2}.
$$
Fourier inversion gives a normalized cosine density with finite third absolute moment. Its [smoothing error](../LegendreConjecture/ZeroSmoothing.lean) decays cubically in distance to the cutoff for each zero, so the local zero count controls the whole tail. One can take $w=1$ above $1/2$. The weight $w(t)=(1-\cos t)/(2\pi)$ works all the way down to zero.

For this weight, [FullCutoff.lean](../LegendreConjecture/FullCutoff.lean) evaluates the single signed average
$$
 Q_n=\int_0^{2\pi}w(t) A_n(t)\,dt
 =\frac1{T_n}\sum_{0<\Im\rho\le 2\pi T_n}
 m_\rho\cos(\Im\rho\log x_n)\,
 \frac{2\pi-y_\rho+\sin y_\rho}{2\pi},
 \qquad y_\rho=\Im\rho/T_n .
$$
At the top endpoint the coefficient vanishes. On an empty interval, the sign of the integrated prime kernel leaves at most the proper-power budget $b_n=o(1)$. If $w(t)R_n(t)\le e$ throughout the window, then $2Q_n\ge1-b_n-2\pi e$.

[ExceptionalTransfer.lean](../LegendreConjecture/ExceptionalTransfer.lean) gives the consequences.

* If the local explicit formula holds eventually, then $D_n=0$ there and at most $O(\log^4 N)$ square intervals per block can be empty. Even $w(t)D_n(t)\le1/128$ suffices for that count.
* For any fixed $\varepsilon>0$, the two eventual bounds $w(t)D_n(t)\le\varepsilon/32$ throughout the window and $Q_n\le1/2-\varepsilon$ imply eventual Legendre. This argument needs neither the aggregate low-cutoff estimate nor a mean-square hypothesis.

The smooth Guinand–Weil identity with critical-line phases is a premise in the first implication. The error estimate controls the difference of discrepancies and gives no bound on $D_n$ by itself. The exceptional count allows an isolated failure in every block, so the second implication still needs control of $Q_n$ at the exceptional anchors. A proof for every positive index would also require matching the start of the tail with a verified finite range.

Run the focused checks from the project root with

```sh
lake --wfail build +LegendreConjecture.ExceptionalTransfer \
  +LegendreConjecture.SamplingLeakage +LegendreConjecture.SamplingSieveBound \
  +LegendreConjecture.LongWindowCriterion
```
