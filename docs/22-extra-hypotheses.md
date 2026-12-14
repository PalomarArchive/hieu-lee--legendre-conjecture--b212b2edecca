# Which extra hypothesis would give Legendre

The earlier routes all stop at the same point. RH and the explicit formula control primes in intervals of length $\sqrt x\log x$, while a square interval has length about $2\sqrt x$. This page asks which additional hypothesis would close that gap, and which natural candidates cannot.

All results below are proved in Lean without custom axioms. RH and the other hypotheses appear only as explicit premises.

A barrier here is a statement about general weights. Delete the weight on every interval $I_{2^k}$. If a hypothesis still holds after this deletion, then no argument that uses only that hypothesis, and so applies to every weight satisfying it, can prove Legendre. The barriers do not show that RH or pair correlation fails to imply Legendre for the actual primes. Deletion does not change the primes, and the deleted weight lacks their remaining arithmetic structure.

## Answer

| Hypothesis | Verdict | Lean |
| --- | --- | --- |
| RH, in the equivalent form: $L(\Lambda,s)-1/(s-1)$ is holomorphic on $\Re s>1/2$ | Insufficient for general weights. The deleted weight has the same property. | [AnalyticBarrier.lean](../LegendreConjecture/AnalyticBarrier.lean) |
| $\psi(x)-x=O(g(x))$ for any $g\gg\sqrt x$, for example the RH bound $\sqrt x\log^2x$ | Insufficient for general weights. The bound survives the deletion. | [DeletionBarrier.lean](../LegendreConjecture/DeletionBarrier.lean) |
| Brun–Titchmarsh in every square interval | Insufficient for general weights. The bound survives the deletion. | same |
| The second moment of $\psi(x+\sqrt X)-\psi(x)-\sqrt X$ is asymptotic to $c\,X^{3/2}\log X$. Under RH this follows from pair correlation. | Insufficient for general weights. The asymptotic survives the deletion. The same holds for every Gaussian-size moment of order $1\le q\le2$. | same |
| A Gaussian-size moment of any order $q>2$ at the scale $\sqrt X$ | **Sufficient** for eventual Legendre | [ShortMoments.lean](../LegendreConjecture/ShortMoments.lean) |
| Any moment of order $q>0$ that is $o(X^{(q+1)/2})$ | **Sufficient** | same |
| Gaussian-size second moments on every window of $L(X)$ centers, with $L(X)\log X/X\to0$ | **Sufficient** | same |
| The same local bound with $X^{3/2}=O(L(X)\sqrt X\log X)$, that is $L\gg X/\log X$ | Insufficient for general weights. The bound survives the deletion. | [DeletionBarrier.lean](../LegendreConjecture/DeletionBarrier.lean) |
| Exact zero data: $L(a,s)+\zeta'(s)/\zeta(s)$ extends holomorphically to $\Re s>-1/2$ with polynomial growth, so the poles in the critical strip are the zeta zeros with their multiplicities | Insufficient for general weights. A symmetric relocation of the weight on every $I_{2^k}$ keeps this property. See the [spectral barrier](23-spectral-barrier.md). | [SpectralBarrier.lean](../LegendreConjecture/SpectralBarrier.lean) |
| A moment of order $q>0$ of the smoothed sum over nontrivial zeros, $o(X^{(q+1)/2})$ at scale $\sqrt X$ | **Sufficient**, unconditionally | [ZeroMoments.lean](../LegendreConjecture/ZeroMoments.lean) |

An argument that uses only information at the level of pair correlation, through these arithmetic consequences, cannot work. What is needed is control beyond the second moment at the scale $\sqrt x$. Two forms of that control suffice. One is a super-quadratic moment. For an even order such as $q=4$ the absolute moment equals the signed one, and the signed moment corresponds to four-point correlations of zeros. An odd signed moment, such as one controlled by three-point correlations, can cancel and does not bound the absolute moment. The other is second-moment control localized to windows of $o(X/\log X)$ centers. Both thresholds, $q=2$ and $L\asymp X/\log X$, are sharp up to constants. On one side the hypothesis implies Legendre. On the other side some weight satisfies it and has no prime mass in infinitely many square intervals.

For example, take the Montgomery–Soundararajan moment conjecture[^ms] at $h=\sqrt X$ for any single even order $k\ge4$. It predicts a $k$-th moment of size $X(h\log X)^{k/2}$, which already implies eventual Legendre. They derive the formula from a strong uniform Hardy–Littlewood conjecture only for $h\le X^{1/k-\delta}$. That range does not reach $\sqrt X$ for $k\ge3$. The range $X^\delta\le h\le X^{1-\delta}$ is conjectured[^chan].

## Notation

A weight is a function $a:\mathbb N\to\mathbb R$. The model weight is $\Lambda$. Put
$$
\Delta_a(x,H)=\sum_{x<m\le x+H}a(m)-H,\qquad
M_q(a,X)=\sum_{X\le x<3X}\bigl|\Delta_a(x,\lfloor\sqrt X\rfloor)\bigr|^q .
$$
For $a=\Lambda$, $\Delta_\Lambda(x,H)=\psi(x+H)-\psi(x)-H$. The Gaussian scale is $G_q(X)=X^{1+q/4}(\log X)^{q/2}$. Goldston and Montgomery[^gm] proved that, under RH, pair correlation is equivalent to $\int_1^X(\psi(x+h)-\psi(x)-h)^2dx\sim hX\log(X/h)$ uniformly in $h\le X^{1-\varepsilon}$. At the single scale $h=\sqrt X$ this gives $M_2\asymp G_2$. The single-scale statement is a consequence of pair correlation, not an equivalent form of it. The barrier below concerns this single scale. The numerical check below agrees.

## Persistence: why moments above order two suffice

If $I_n=(n^2,(n+1)^2)$ contains no prime, then for every integer $x\in[n^2,n^2+n]$ and every $H\le n$ the window $(x,x+H]$ lies inside $(n^2,n^2+2n]$. It meets only proper prime powers, whose total weight $B_n$ is $O(\log^2 n)$ ([PrimePowers.lean](../LegendreConjecture/PrimePowers.lean)). Hence
$$
\Delta_\Lambda(x,H)\le B_n-H\qquad(n^2\le x\le n^2+n,\ H\le n).
$$
The deficit is about $-\sqrt X$ and persists on $n+1\asymp\sqrt X$ consecutive centers. With $X=n^2$, every moment satisfies
$$
M_q(\Lambda,X)\ \ge\ (n+1)(n/2)^q\ \asymp\ X^{(q+1)/2}
$$
once $n$ is large. Lean proves this as `eventually_windowMoment_ge_of_empty`. Consequently $M_q=o(X^{(q+1)/2})$ for a single $q>0$ forces eventual Legendre (`eventuallyLegendre_of_blockMoment_isLittleO`). Comparing exponents, $G_q=o(X^{(q+1)/2})$ exactly when $q>2$. For $q\le2$ instead $X^{(q+1)/2}=o(G_q)$. Lean proves both directions (`gaussianScale_isLittleO`, `isLittleO_gaussianScale`) and the corollary `eventuallyLegendre_of_blockMoment_isBigO_gaussianScale`.

The local form uses the same lower bound on one window. A uniform bound $\sum_{y\le x<y+L}|\Delta|^q\le K\,L(\sqrt X\log X)^{q/2}$ for $X\le y\le3X$ forces eventual Legendre when $L\ge\sqrt X+1$ and $L(\log X)^{q/2}/X^{q/4+1/2}\to0$ (`eventuallyLegendre_of_local_windowMoment`). For $q=2$ the condition is $L\log X/X\to0$.

### A second term resolves the distinction

The [local variance proof](24-local-variance.md) uses a different kind of precision. Fix the integer length $h=n$ and take the difference of the prefix variances at $X=n^2+n$ and $X=n^2$. This is exactly a local second moment over $n$ centers. The two main terms of the sharper variance conjecture differ by $o(n^3)$ between these endpoints. Remainders $o(hX)$ therefore suffice for eventual Legendre, even if the conjecture is assumed only along $h=\lfloor\sqrt X\rfloor$. The leading asymptotic's error $o(hX\log(X/h))$ need not be this small.

## The deletion barrier for leading moment asymptotics

Let $a'$ be $a$ with its weight removed from every $I_{2^k}$ ([WeightDeletion.lean](../LegendreConjecture/WeightDeletion.lean)). Then $a'$ carries no prime mass in infinitely many square intervals. Each statement below is proved for every nonnegative weight that satisfies the eventual mass bound $\sum_{m\in I_n}a(m)\le Cn$. Lean proves the bound for $\Lambda$ with $C=200$ from the repository's Brun–Titchmarsh estimate (`massBound_vonMangoldt`).

* The deleted mass up to $x$ is $O(\sqrt x)$. Any global bound $\sum_{m\le x}a(m)-x=O(g)$ with $\sqrt x=O(g)$ transfers to $a'$ (`globalError_deleteDyadic`).
* At most two deleted intervals meet the windows of one block, and each has mass $O(\sqrt X)$. Only $O(\sqrt X)$ centers see any deleted weight. So the $q$-th moment of $\Delta_a-\Delta_{a'}$ over a block is $O(X^{(q+1)/2})$ (`blockMoment_deletion_isBigO`).
* By Minkowski's inequality, for $q\ge1$ an asymptotic $M_q(a,X)=f(X)+o(f(X))$ transfers to $a'$ whenever $X^{(q+1)/2}=o(f)$ (`blockMoment_deleteDyadic_asymptotic`). For $f=cG_q$ with $1\le q\le2$ this condition holds.
* `vonMangoldt_gaussian_moment_barrier`: if $\Lambda$ has $M_q\sim cG_q$ for some $1\le q\le2$, then $\Lambda'$ also satisfies $M_q\sim cG_q$ and the mass bound, lies between $0$ and $\Lambda$, and misses infinitely many square intervals. `not_forall_legendre_of_gaussian_moment` gives the abstract form: no implication from these hypotheses to eventual Legendre can hold for all weights.
* For local windows of $L\le X$ centers, a Gaussian-size bound transfers with a new constant when $X^{(q+1)/2}=O(L(\sqrt X\log X)^{q/2})$ (`local_windowMoment_deleteDyadic`). Without $L\le X$ the transfer fails. Take $q=4$, $a\equiv1$ and $L=\lfloor X^{7/4}\rfloor$: the moment of $a$ is zero, while after deletion it is of order $X^{23/8}$.

The two halves meet: the persistence lower bound $X^{(q+1)/2}$ is exactly the size of one deletion.

## Zero-free half-planes do not see the deletion

Write $\Lambda'$ for the deleted von Mangoldt weight and $d=\Lambda-\Lambda'$. The weight $d$ lives on $\bigcup_kI_{2^k}$, so $\sum_m d(m)m^{-\sigma}\ll\sum_k k\,2^k4^{-k\sigma}<\infty$ for $\sigma>1/2$. Hence $L(d,s)$ is analytic on $\Re s>1/2$, and $L(\Lambda',s)=-\zeta'/\zeta(s)-L(d,s)$ for $\Re s>1$. Say a weight is half-plane regular if $L(a,s)-1/(s-1)$ continues analytically to $\Re s>1/2$. Lean proves the following.

* $\Lambda'$ is half-plane regular if and only if $\Lambda$ is (`halfPlaneRegular_deleteDyadic_iff`).
* $\Lambda$ is half-plane regular if and only if RH holds (`halfPlaneRegular_vonMangoldt_iff_rh`). One direction removes the pole of $-\zeta'/\zeta$ at $1$. For the other, a zero with real part above $1/2$ would give a pole with residue $-m_\rho\ne0$, and the functional equation reflects zeros left of the line.
* So $\Lambda'$ is half-plane regular if and only if RH holds (`halfPlaneRegular_deleteDyadic_iff_rh`). `rh_barrier` adds that $0\le\Lambda'\le\Lambda$ and that $\Lambda'$ has no prime mass in infinitely many square intervals.

The deleted weight thus satisfies a property equivalent to RH. An argument that uses RH only through the analytic behavior of the generating Dirichlet series to the right of the critical line therefore cannot prove Legendre. The repository's RH arguments go further: they use the zeros on the line through the full explicit formula. The deleted weight has no such formula, so this barrier does not apply to them. They are covered instead by the moment barrier above, as long as the zero information enters through moments of order at most two. The [spectral barrier](23-spectral-barrier.md) covers part of that ground: a relocated weight keeps the exact zeros as the poles of its Dirichlet series in $\Re s>-1/2$, but not the exact explicit formula.

## The criterion on the zero side

The [positive-axis Guinand–Weil formula](19-positive-axis-formula.md) makes the moment criterion a statement about zeros. Fix a smooth $\varphi$ with $0\le\varphi\le1$, support in $(0,1)$ and $c_\varphi=\int\varphi>0$. For $x\ge2$ and $0<H\le x$ use the test $F(y)=e^{y/2}\varphi((e^y-x)/H)$ and $W=\int e^{(s-1/2)y}F(y)\,dy$. Unconditionally,
$$
\sum_m\Lambda(m)\varphi\!\left(\frac{m-x}{H}\right)=Hc_\varphi-T_\varphi(x,H)-Z_\varphi(x,H),
\qquad |T_\varphi|\le1,
$$
where $T_\varphi$ is the sum over the trivial zeros and $Z_\varphi(x,H)=\sum_\rho m_\rho\,\Re W(\rho)$ runs over all other zeros with multiplicity (`smoothed_explicit_formula`). Under RH, $\Re W(1/2+i\gamma)=\int\cos(\gamma y)F(y)\,dy$. This is an exponential sum over zeros at frequency $\log x$, effectively cut off at $|\gamma|\lesssim x/H$.

An empty $I_n$ forces $Z_\varphi(x,n)\ge c_\varphi n/2$ at every center $x\in[n^2,n^2+n]$ for large $n$. Therefore the following hold, without assuming RH:

* `eventuallyLegendre_of_nontrivialZeroSum_lt`: a single center per interval with $Z_\varphi(x,n)<c_\varphi n/2$ suffices.
* `eventuallyLegendre_of_zeroBlockMoment_isLittleO`: $\sum_{X\le x<3X}|Z_\varphi(x,\lfloor\sqrt X\rfloor)|^q=o(X^{(q+1)/2})$ for a single $q>0$ suffices.

The trivial bound is $|Z_\varphi(x,\sqrt x)|\ll\sqrt x\log x$, from about $\sqrt x\log x$ zeros up to height $\sqrt x$. Under RH and pair correlation the mean square is of size $\sqrt X\log X$ per center, so the $q=2$ moment misses by a factor of $\log X$. For even $q=k$, expanding $|Z_\varphi|^k$ gives a $k$-fold sum over zeros averaged over $\log x$. So the missing input is, for example, a bound on four-point correlations of zeros at Montgomery's scale $\alpha=\log x/\log T\approx2$. This range lies outside the Fourier support where Rudnick and Sarnak[^rs] proved the $n$-level correlations.

## Numerical check

[check_short_moments.py](../scripts/check_short_moments.py) computes $M_2$ and $M_4$ for $\Lambda$ and for $\Lambda'$ in blocks up to $X=10^7$. "Threshold" is $X^{(q+1)/2}/2^q$. The criterion fires when the threshold ratio drops below one.

| weight | $q$ | $X=10^4$ | $10^5$ | $10^6$ | $10^7$ |
| --- | --- | --- | --- | --- | --- |
| $\Lambda$ | 2 | 0.79 / 29.1 | 0.92 / 42.4 | 0.91 / 50.5 | 0.90 / 58.3 |
| $\Lambda$ | 4 | 1.09 / 14.8 | 1.34 / 9.02 | 1.23 / 3.77 | 1.25 / 1.65 |
| $\Lambda'$ | 2 | 1.01 / 37.3 | 1.16 / 53.4 | 1.05 / 57.8 | 1.04 / 67.3 |
| $\Lambda'$ | 4 | 3.31 / 45.0 | 7.36 / 49.4 | 9.28 / 28.3 | 25.3 / 33.3 |

Each entry gives $M_q/G_q$ and then $M_q/\text{threshold}$. For $\Lambda$ both moments stay at the Gaussian scale. The $q=2$ threshold ratio grows like $\log X$, while the $q=4$ ratio decays like $X^{-1/2}\log^2X$ and reaches $1.65$ at $10^7$. Deletion raises $M_2/G_2$ by 14% to 28%, while it multiplies $M_4/G_4$ by 3 at $X=10^4$ and by 20 at $X=10^7$. Each of the four sampled blocks meets a deleted interval. Some blocks, such as $X=(2^k+1)^2$ for $k\ge3$, meet none and are unchanged. If $M_q(\Lambda,X)\asymp G_q$, the deletion bound gives a relative $q=2$ change of $O(1/\sqrt{\log X})$ in every block, by Minkowski, and a $q=4$ factor of at most order $\sqrt X/\log^2X$. When the block contains the left half of a deleted interval, the persistence argument applied to $\Lambda'$ shows that the $q=4$ factor reaches this order. This is evidence only and proves nothing for large $X$.

## Limits

The barriers are statements about weights. They show that no proof can use only the listed properties of $\Lambda$. The [spectral barrier](23-spectral-barrier.md) shows that the exact zeros, used only through contour shifts in $\Re s>-1/2$, do not suffice either. A proof that uses the functional equation through an exact explicit formula is not excluded. Littlewood's theorem $\psi(x)-x=\Omega_\pm(\sqrt x\log\log\log x)$ shows that the global bounds strong enough to imply Legendre ($|\psi(x)-x|\le c\sqrt x$ with $c<1$) are false. The global bounds that may hold are of the deletion-stable size.

[^ms]: H. L. Montgomery and K. Soundararajan, *Primes in short intervals*, Comm. Math. Phys. 252 (2004), 589–617.
[^gm]: D. A. Goldston and H. L. Montgomery, *Pair correlation of zeros and primes in short intervals*, in Analytic Number Theory and Diophantine Problems, Birkhäuser (1987), 183–203.
[^chan]: T. H. Chan, *Higher moments of primes in short intervals I*, [arXiv:math/0409530](https://arxiv.org/abs/math/0409530), introduction. Under RH, Chan also proves that the fixed-length and proportional-length forms of these moment asymptotics are equivalent.
[^rs]: Z. Rudnick and P. Sarnak, *Zeros of principal L-functions and random matrix theory*, Duke Math. J. 81 (1996), 269–322.
