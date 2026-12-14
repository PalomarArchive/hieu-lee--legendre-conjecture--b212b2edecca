# A uniform bound for the signed zero average

The [sine-weighted criterion](26-sine-bandwidth.md) uses a shorter cutoff and a separate pointwise upper-bound hypothesis.

Write $x_n=n^2+n+1/2$, $v_m=(m-x_n)/n$, $I_n=(n^2,(n+1)^2)$ and let $Q_n$ be the [signed zero average](20-exterior-margin.md). Use the even kernel
$$
 g(v)=\frac{1-\cos(2\pi v)}{2\pi^2v^2(1-v^2)},\qquad
 M_n=\frac{\log n}{n}\sum_{p\in I_n}g(v_p).
$$
All sums indexed by $p$ here run over primes. The kernel is continuously extended at $0,\pm1$. The half-integer center ensures that $v_m$ never takes any of these values for integer $m$ and $n\ge1$. The terms of $M_n$ are nonnegative.

## What is proved

The [Lean theorem](../LegendreConjecture/PointwiseAverage.lean) uses RH. For some $c>0$, for each $\varepsilon>0$, and for every sufficiently large $n$,
$$
 \frac12+\frac{c}{\log^3 n}
 \le Q_n+M_n
 \le 0.622225+\frac{\varepsilon}{\log^3 n}.
$$
In particular $Q_n<0.6223$ eventually, including at exceptional indices. The [replay](../scripts/upstreams/checked/CriticalAverages.lean) supplies RH. The estimate does not need abc. There is no explicit starting index here.

Lean also derives two stronger estimates from RH and the [short-interval inequality](../LegendreConjecture/IwaniecBins.lean) stated as an external hypothesis.

* The [finite mesh estimate](../LegendreConjecture/PointwiseAverage.lean) gives $Q_n+M_n<3/5$ eventually under RH and a short-interval density estimate. The [bin theorem](../LegendreConjecture/IwaniecBins.lean) derives that density estimate from the stated open-left inequality, including rounding and the possible prime at the left endpoint.
* The [limiting estimate](../LegendreConjecture/IwaniecExterior.lean) gives $\limsup (Q_n+M_n)\le 1/2+(36/11)I$. The [numerical theorem](../LegendreConjecture/IwaniecLimit.lean) bounds this by $0.599162$. It uses [the full kernel integral](../LegendreConjecture/FullKernelIntegral.lean) and a finite Taylor upper bound for the central integral. The independent series check below gives a strict inequality.

Neither upper bound gives $Q_n\le1/2+o(\log^{-3}n)$. The missing information concerns the central primes. If the proposed bound holds, the lower estimate forces $M_n\gg \log^{-3}n$. Since $g\le1$, this would give $\gg n/\log^4 n$ primes in **every** sufficiently large square interval.

## An equivalent sign test on a finite prime sum

For a fixed $D\ge1$, define
$$
 S_n(D)=\sum_{|p-x_n|\le D n\log n} g(v_p).
$$
The [two-sided comparison](../LegendreConjecture/Overshoot.lean) gives some $c_D>0$ and, eventually,
$$
 \frac{c_D}{\log^3 n}\le
 \frac{2\log n}{n} S_n(D) - (1-2Q_n)
 \le \frac{102400002}{D^3\log^3 n}.
$$
Thus under RH the requested one-sided bound is **equivalent** to eventual strict positivity of $S_n(D)$ for every fixed $D\ge1$. The starting index can depend on $D$. The forward direction takes the error tolerance smaller than $c_D/2$. For the reverse direction first choose $D$ sufficiently large for the desired tolerance, then let $n$ grow.

The proof retains the sign of the omitted terms in the [previous exterior estimate](20-exterior-margin.md). Write $u_m=(n+2)\log(m/x_n)$, and use the nonnegative weights $b_m$ defined there. Put $H=D\log n$.

1. The [offset comparison](../LegendreConjecture/LinearOffset.lean) puts $|u_m|\le H/8$ inside $|v_m|\le H$, which is itself inside $|u_m|\le8H$. Every discarded term is nonpositive. [Summing the quartic tail](../LegendreConjecture/CubicTail.lean) by bins bounds the magnitude by $102400000/H^3$.
2. [Widen the window](../LegendreConjecture/BroadMass.lean) to $R=D'\log n$ with $D'\ge10^6D$. Its mass is at least $R/2$ while the retained terms have mass at most $2000(16H+1)$. The omitted part still carries at least $R/3$ inside $|u_m|\le R$. Removing narrow neighborhoods of the integer zeros of $g$ gives a [strict negative contribution](../LegendreConjecture/LogarithmicTail.lean) of magnitude $\gg_D \log^{-3} n$.
3. Inside the linear window [proper powers](../LegendreConjecture/LocalPowers.lean) contribute $O(H\log^2 n/n)$ by grouping them by square cell and exponent. [Linearization](../LegendreConjecture/LocalPrimeScore.lean) replaces the prime weights by $2\log n/n$ and the arguments by $v_p$. The additional error is $O_\eta(H^3\log n/n)$ using a Lipschitz estimate on $g$. All these errors and the sharpening cost are $o_D(\log^{-3} n)$ for a fixed smooth bump.

## Sieve and kernel bounds

For a prime offset bin of width $1/2048$ in $n^2/2\le p\le2n^2$, denote the bound for its mass with weights $2\log n/n$ by $B/2048$.

The [dual sieve](../LegendreConjecture/HarmonicSieve.lean) assigns to $k$ the weight $\mu(k)\sum_{m\le R,\,\operatorname{rad}(m)=k}1/m$. This retains the full harmonic sum $G=\sum_{m\le R}1/m$ in the linear term. On each fiber, $\varphi(k)\sum 1/m\le1$ by an [injection into divisors](../LegendreConjecture/RadicalFiber.lean). The diagonal term is therefore at most $G$. For the rounding error use $d\mid\operatorname{rad}(m)\Rightarrow d\mid m$. The bound for a length-$L$ integer interval above $R$ is
$$
 \#\{p\}\,G^2\le L G+4R^2.
$$
Taking $R=\lfloor\sqrt n\rfloor$ gives $2G\ge\log n$. This [proves](../LegendreConjecture/LinearSieve.lean) the bin bound for $B=4.004$ eventually.

The [kernel estimate](../LegendreConjecture/ExteriorBudget.lean) uses 14,336 bins on each side between radii $1$ and $8$. Fold the sine argument to distance $t\le 1/2$ from the nearest integer and use
$$
 |\sin(\pi t)|\le\pi t(1-1.64t^2+0.82t^4).
$$
The [integer certificate](../LegendreConjecture/EnvelopeSum.lean) rounds each rational upper bound up to a multiple of $10^{-7}$ and checks the sum is at most $62.36$ on each side. For $|u|\ge x\ge8$ the [remaining bound](../LegendreConjecture/FarEnvelope.lean) is $80(x^{-3}-(x+1/2048)^{-3})$, costing at most $80/8^3$ per side. This gives, for every $\varepsilon>0$ and all sufficiently large $n$,
$$
 Q_n+M_n\le \frac12+B\frac{62.36+80/8^3}{2048}
          +\frac{\varepsilon}{\log^3 n}.
$$
The coefficient of $B$ is exactly $50013/1638400$. The two exterior sides cancel the factor $1/2$ in passing from $2Q_n$ to $Q_n$.

## Using the stronger short-interval estimate

[Carneiro, Milinovich and Soundararajan, sections 1.2 and 5.2.2](https://arxiv.org/pdf/1708.04122) bound a Fourier tail by prime counts. Here the bins have length a small fixed fraction of $\sqrt{x_n}$. To justify such lengths start below the square-root scale. [Iwaniec, Theorem 14 and the exponent pair below it, p. 121](https://www.jstage.jst.go.jp/article/jmath1948/34/1/34_1_95/_pdf#page=27) gives, for fixed $1/3<\theta<1/2$ and $\delta>0$, eventually
$$
 \pi(x+x^\theta)-\pi(x)
 < \frac{2+\delta}{(5\theta/3-2/9)}\frac{x^\theta}{\log x}.
$$
The coefficient approaches $36/11$ as $\theta\uparrow1/2$ and $\delta\downarrow0$. This use of the result only needs exponents sufficiently close to $1/2$.

Fix $b>36/11$. Choose the exponent and tolerance to leave strict slack below $b$. Including the left endpoint costs at most one prime, which is absorbed by this slack. In $[n^2/2,2n^2]$, $2\log n/\log x=1+O(1/\log n)$ uniformly. Cover a bin of any fixed linear width $h>0$ by successive intervals of length $x^\theta$ starting at the first uncovered prime. Their interiors are disjoint and total length is at most $hn+(2n^2)^\theta=hn+o(n)$. Thus eventually every such bin has normalized mass at most $bh$. For the specific mesh, the [Lean transfer](../LegendreConjecture/DensityTransfer.lean) takes the bound with coefficient $3.2729$ on closed intervals and proves that $B=3.273$ works. The external input is the short-interval theorem itself.

## The limit of the exterior estimate

Set $f=-g$ on $[1,\infty)$ and $I=\int_1^\infty f(v)\,dv$. Use the comparison with $D=1$. All contributing primes lie in $[n^2/2,2n^2]$ for large $n$. For a fixed $h=1/q$ with $q$ a positive integer, the preceding bin bound yields
$$
 \limsup_{n\to\infty}(Q_n+M_n)
 \le \frac12 + b h \sum_{j\ge0}
 \sup_{1+jh\le v\le1+(j+1)h} f(v).
$$
The truncation error tends to zero at fixed $D$. Endpoints can be assigned to just one bin. The kernel is continuous at $1$, and its $O(v^{-4})$ decay makes the tails of the upper sums uniformly small for $0<h\le1$. Taking $h\downarrow0$ and then $b\downarrow36/11$ gives $1/2+(36/11)I$. With just the harmonic sieve, the same argument gives $1/2+4I$ since the bin mass is at most $4h+o(1)$ for each fixed $h$.

Use $1/(v^2(v^2-1))=\frac12((v-1)^{-1}-(v+1)^{-1})-v^{-2}$. Periodicity in the first two integrals and integration by parts in the last give
$$
 I=\frac{\operatorname{Cin}(4\pi)}{4\pi^2}
       +\frac{\operatorname{Si}(2\pi)}{\pi}-\frac12,
\qquad \operatorname{Cin}(x)=\int_0^x\frac{1-\cos t}{t}\,dt,
\quad \operatorname{Si}(x)=\int_0^x\frac{\sin t}{t}\,dt.
$$
Here $\int_0^\infty\sin(t)/t\,dt=\pi/2$. The [rational check](../scripts/check_exterior_integral.py) uses Machin's identity for $\pi$ and Taylor sums with alternating tails. From degree 60 onward the ratios of absolute terms in either series in $\pi^2$ are below one, using $\pi^2<10$. It encloses $I$ between $0.03029923979810696$ and $0.03029923979810698$.

This identifies a limitation of bounding the exterior separately. Even an ideal upper density of one would leave $1/2+I>1/2$. For example, replacing the normalized prime measure by Lebesgue measure outside $[-1,1]$ and zero inside gives exactly that value in the limiting identity. The model respects the upper density bound but is not a model of all the arithmetic properties of primes. A proof at the target scale needs more information about the relation between the center and the exterior.

## A finite check for every window radius

[check_local_score.py](../scripts/check_local_score.py) works directly on the arithmetic side. It uses a sieve of Eratosthenes and rounds each lower bound down to an integer multiple of $10^{-8}$. This is separate from the Lean verification. For $0<t<1$ the chord bound for the sine gives
$$
 g(t)\ge\frac{2\min(t,1-t)^2}{5 t^2(1-t^2)}
$$
using $\pi^2<10$. For $1<t\le4$, the bounds $|\sin(\pi t)|\le\min(1,\pi(t-1))$ and $\pi^2>9$ give
$$
 -g(t)\le\min\left(\frac{t-1}{t^2(t+1)},\frac1{9t^2(t^2-1)}\right).
$$
Beyond radius four use $-g(t)\le4/(27t^4)$. On each side the offset spacing for **all integers** is $1/n$, so the total discarded magnitude is at most
$$
 \frac{8}{27}\left(\frac1{256}+n\int_4^\infty t^{-4}\,dt\right)
 =\frac{8}{27}\left(\frac1{256}+\frac{n}{192}\right).
$$
Every radius $H\ge1$ includes the same central primes. Adding any remaining prime with $|v_p|>1$ can only decrease the score. Thus including every prime up to radius four, then charging the full infinite integer tail, gives a common lower bound for all such radii.

Through $n=8192$ the smallest certified lower bound is $0.13839379$, attained at $n=14$. This verifies the sign on a finite range only. No numerical value of $Q_n$ is inferred at these small indices.

## Why a smaller mesh alone cannot settle the sign

There is an extremal example for the limiting density argument, even with a square-summable sequence of deviations. Fix $B\ge1$ and $R>1$. On the linear offset axis choose a density $\rho$ equal to zero on $[-1,1]$, equal to $B$ for $1<|v|\le R$, and equal to one elsewhere. Its mass on any interval of length $h$ is at most $Bh$. Its mass on an interval of length $L$ differs from $L$ by $O_{R,B}(1)$, uniformly in the center.

Define the model quantities at the square-spacing limit by
$$
 q_j=\tfrac12\left(1-\int_{\mathbb R}g(v-2j)\rho(v)\,dv\right),\qquad j\in\mathbb Z.
$$
Here $\int_{\mathbb R}g=1$. Indeed, split $1/(v^2(1-v^2))=1/v^2+1/(1-v^2)$. The term with $1/v^2$ integrates to one after normalization, by integration by parts and the Dirichlet integral. The other term integrates to zero by partial fractions at $\pm1$, periodicity of the numerator, and oddness on symmetric intervals. The limits of integration can be shifted by one at a cost tending to zero. Thus $q_j$ is an integral against the compactly supported defect $1-\rho$. Quartic decay gives $q_j=O_{R,B}((1+|j|)^{-4})$, in particular $\sum_j q_j^2<\infty$.

At the missing center,
$$
 q_0=\frac12+B\int_1^R f(v)\,dv+\int_R^\infty f(v)\,dv.
$$
This approaches $1/2+BI$ as $R\to\infty$. For $B=1$ even the neighboring deviations are nonpositive, since their translated kernels are nonpositive on the missing interval. Consequently a local density cap, correct mass on broad windows and finite energy are jointly compatible with an isolated failure in this model. It has no zeta zeros and no prime factorization constraint. The example tests the logical reach of those three estimates only.

## Other inputs examined

The [OpenAI additive sieve](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PrimeGaps/AdditiveSieve.lean) controls a quadratic form by row sums. A large-sieve bound of this kind still allows a single large summand. The [two-point correlation theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean) has a power-of-log saving for a Liouville sum over a prefix, with coefficients fixed before the implied constant is chosen. Differencing two such estimates at height $n^2$ gives an error scale $n^2/\log^c n$, which exceeds the length $2n$ for any fixed $c$. Using it here would require an additional localization argument.
