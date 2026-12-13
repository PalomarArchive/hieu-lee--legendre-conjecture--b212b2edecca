# A one-sided test using finitely many zeros

This paper argument gives a quantitative version of the [exact cosine test](10-exact-cosine-filter.md). It assumes RH. The shorter cutoff also uses abc. It does not establish the sign required for Legendre.

## Statement

Let $X=n(n+1)$ be the **geometric** center, $N=n+1$ and $w=\log(1+1/n)$. For sufficiently large $n$, the one-sided statistic $D_Y$ defined below satisfies
$$
 I_n\text{ contains a prime}\quad\Longleftrightarrow\quad D_Y>\tau.
$$
With RH alone one can take $Y=10^4 N^2\log^2 n$ and $\tau=\exp(-40\log^2 n)$. With abc at exponent $84/83$ one can take $Y=10^4 N^2\log n$ and $\tau=n^{-22}$. The latter has a polynomial separation margin. These are asymptotic assertions. No starting index is claimed.

The test uses a positive combination of cumulative cosine sums up to $Y$, an archimedean integral up to $Y$, the pole terms, and proper prime powers formed from small primes. Exact integration and evaluation are understood. Using it numerically would require certified errors for all these inputs. Counting zeros to that height is expensive compared with sieving a single interval.

## The filter and the statistic

Let $v_m=\log(m/X)$ and $z_m=v_m/w$. Take the functions $Q$ and $H$ from the exact test, with $Q$ extended evenly to the line. Here $H$ denotes the isolated filter normalized by its value at zero. Let $J$ be the proper prime powers strictly between the squares. None equals $X$ since $n$ and $n+1$ are coprime and both greater than one. Include a further filter at the common absolute endpoint frequency $1$, so the method does not need primality of the endpoints' roots. Put
$$
 R(z)=H(z)\prod_{j\in J}H(z/z_j),\qquad
 \Delta=\frac{1}{wN^2},\qquad
 \sigma=\frac{\Delta}{40\sqrt A}.
$$
Here $A=\log^2 n$ in the first version and $A=\log n$ in the second. Write $q=Q*G_\sigma$ for convolution with a probability Gaussian of standard deviation $\sigma$. Define
$$
 \begin{aligned}
 F(s)&=q(z)R(z)\operatorname{sinc}(z),\qquad z=(s-\log X)/w,\\
 h(t)&=\int_\mathbb R F(s)e^{its}\,ds,\\
 M_Y&=h(i/2)+h(-i/2)-F(0)\log\pi
 +\frac{1}{2\pi}\int_{-Y}^Y h(t)\Re\frac{\Gamma'}{\Gamma}(1/4+it/2)\,dt,\\
 D_Y&=M_Y-2\Re\sum_{0<\gamma\le Y}h(\gamma),\qquad Y=10^4N^2 A .
 \end{aligned}
$$
The symmetric integral is real. The [Guinand–Weil formula](https://arxiv.org/pdf/1708.04122#page=17) with angular frequency convention gives
$$
 D_\infty=\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}(F(\log m)+F(-\log m)).
$$
One may use the even part of $h$ in this identity.

## Positive weights and vertical truncation

Let $K$ be the half cosine transform of $qR$, namely $\int_0^\infty q(z)R(z)\cos(tz)\,dz$. Before multiplying by $R$, this is $K_0(t)e^{-\sigma^2t^2/2}$, where $K_0$ is the nonnegative even decreasing base kernel of the exact test. Multiplication by $R$ averages translates by symmetric probability measures, each a convex mixture of an atom at zero and two uniform boxes. The resulting $K$ is nonnegative, even and decreasing for $t\ge0$. We have
$$
 h(t)=w e^{it\log X}\int_{-1}^1 K(wt+s)\,ds.
$$
Since the amplitude is nonnegative and decreasing, summation by parts writes $2\Re\sum_{0<\gamma\le Y}h(\gamma)$ as a nonnegative weighting of $\sum_{0<\gamma\le V}\cos(\gamma\log X)$, with a nonnegative boundary weight at $Y$.

Each $|z_j|\ge\Delta$ by the integer spacing from $X$. For each exponent $r\ge2$ there is at most one $r$-th power in the interval. Thus $|J|\le4\log n$ for large $n$. In the shorter version $|J|\le2$ eventually, as proved below. The total radius of the averaging measures is bounded by
$$
 S\le \tfrac{3\pi}{2}(1+|J|)/\Delta=o(wY).
$$
The base cosine transform is bounded in fixed horizontal strips. Its Gaussian factor gives the required strip decay after finitely many real translations, so the explicit formula applies. For $t\ge Y$,
$$
 |h(t)|\ll w \exp(-\sigma^2 w^2 t^2/8).
$$
Indeed $wt-1-S\ge wt/2$ eventually. As $\sigma wY=250\sqrt A$, the standard $O(\log(2+t))$ zero count in each unit strip and Stirling's formula make both truncation errors $O(e^{-100A})$. For example, split the integral and zero sum into dyadic blocks from $Y$. The first costs $O(wY\log(2Y)e^{-250^2 A/8})$ and subsequent Gaussian exponents grow by a factor of four per block.

## Separation on the prime side

Every interior integer satisfies $|z_m|\le1-\Delta$, so averaging $Q$ over Gaussian displacements of size at most $\Delta/2$ gives $q(z_m)\gg\Delta^2\gg n^{-2}$. Also $\operatorname{sinc}(z_m)\ge\sin(1)$. The endpoints disappear exactly, as do interior proper prime powers. For an exterior integer other than an endpoint, $|z_m|\ge1+\Delta/2$. Since $|H|\le1$, the Gaussian tail costs at most $2e^{-200 A}$ there. The same estimate applies to the negative log terms. Summing for $m\le 10X$ costs $O(\sqrt X\log X\,e^{-200A})$. For $m>10X$, grouping in dyadic blocks gives a convergent tail with the exponent bounded above by $-cN^4 A(1+k)^2$ in block $k\ge0$. Thus all unwanted terms together cost $O(e^{-100A})$.

For a prime $p\in I_n$ and $j\in J$,
$$
 \big||v_p|-|v_j|\big|\ge N^{-4}.
$$
For equal signs this follows from $|p-j|\ge1$. For opposite signs use $|pj-X^2|\ge1$ since $p>n+1$ does not divide $X$. In both cases apply $|\log a-\log b|\ge |a-b|/\max(a,b)$. Thus $\big||z_p/z_j|-1\big|\gg n^{-3}$. The endpoint factor satisfies the same lower separation. By the [checked isolated-filter bound](../LegendreConjecture/IsolatedFilter.lean), every factor is $\gg n^{-6}$ at $z_p$.

A single prime therefore contributes at least
$$
 c\,n^{-3}\log n\,(c' n^{-6})^{1+|J|}
$$
for absolute $c,c'>0$. This exceeds $2e^{-40\log^2 n}$ eventually in the first version and $2n^{-22}$ in the second. All interior prime contributions are positive, proving the two equivalences.

## Where abc helps

Suppose three proper prime powers lie in the interval. None is a square. At most one is a cube and at most one is a fifth power, so one has exponent at least seven. Choose it and one other, say $p^r$ and $q^s$ with $r\ge7$ and $s\ge3$. The bases differ since a factor of two already exceeds the ratio of the endpoints for $n\ge3$. Let $c$ be the larger, $d$ their difference. Applying $c^{83}\le K\operatorname{rad}(abc)^{84}$ to the smaller plus $d$ gives
$$
 c^{83}\le K(pq)^{84}d^{84}\le K c^{40}(2n)^{84}.
$$
As $c>n^2$, this forces $n^2<K2^{84}$. [PowerFilterCount.lean](../LegendreConjecture/PowerFilterCount.lean) treats the abc inequality as an explicit input. The Gaussian truncation and quantitative spectral separation are paper arguments.
