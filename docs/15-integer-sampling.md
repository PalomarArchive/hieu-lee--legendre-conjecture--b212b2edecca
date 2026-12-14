# Sampling individual integers from a finite set of zeta zeros

The [moving-window test](14-alignment-orbits.md) pays a price for probing only the midpoint. Here the center runs over **all** integers $m$ between the squares. The first formula gives a robust threshold at each center, with nonnegative weights on cumulative cosine sums under RH. A second construction reduces the height using a sieve, at the cost of potentially severe cancellation. Neither construction proves that some sample passes the threshold.

[SamplingTransfer.lean](../LegendreConjecture/SamplingTransfer.lean) proves the first reconstruction and classification under RH. The version with off-line zeros and the shorter sieve construction remain paper arguments. Zeros are counted with multiplicities. The threshold for classification is asymptotic and assumes exact zero data.

## 1. A finite formula for the von Mangoldt function

Fix $0<a<\pi/4$ and put
$$
 f(v)=\operatorname{sinc}(\pi v)\operatorname{sinc}^4(av),\qquad
 W(y)=\int_{\mathbb R}f(v)e^{iyv}\,dv,\qquad B=\pi+4a.
$$
The sinc convention is $\sin v/v$ with value one at zero. The function $W$ is the indicator of $[-\pi,\pi]$ convolved with four uniform probability densities on $[-a,a]$. This follows by Fourier inversion of the boxes. In particular $W$ is even, equals one for $|y|\le\pi-4a$, vanishes for $|y|\ge B$ and decreases weakly for $y\ge0$. For the last assertion a box average of an even decreasing profile has derivative proportional to the right endpoint value minus the left endpoint value, nonpositive on the positive half-line. For the first box one can use the length of the overlap directly. See also [VerticalWeight.lean](../LegendreConjecture/VerticalWeight.lean).

**Claim.** Define
$$
 D_m=1-2\Re\sum_{0<\gamma\le Bm}m^{\rho-1}
 \left[W(\gamma/m)-\frac{i(\beta-1/2)}{m}W'(\gamma/m)\right].
$$
Then, uniformly for integers $m\to\infty$,
$$
 D_m=\Lambda(m)+O_a(\log m/m). \tag{1}
$$
Under RH this specializes to
$$
 D_m=1-\frac{2}{\sqrt m}\sum_{0<\gamma\le Bm}W(\gamma/m)\cos(\gamma\log m).
$$
By partial summation, the sum after the minus sign, before scaling, is a nonnegative weighted average of the cumulative cosine sums at this center. The derivative term in the general version accounts for the real parts of the zeros.

**Proof.** Use the positive log-axis [Guinand–Weil formula](https://arxiv.org/pdf/1708.04122#page=17), in the normalization of the [local derivation](09-one-sided-zeros.md#1-a-local-explicit-formula-for-sharp-cutoffs). For smooth $G$ supported compactly in $(0,\infty)$ it reads
$$
 \sum_{k\ge2}\frac{\Lambda(k)}{\sqrt k}G(\log k)
 =\int G(s)\left(e^{s/2}-\frac{e^{-s/2}}{e^{2s}-1}\right)ds
 -\sum_\rho\int G(s)e^{(\rho-1/2)s}ds. \tag{2}
$$
This follows also by shifting the Mellin contour for $-\zeta'/\zeta$ past the pole and zeros. Fix a smooth real bump $\eta$ supported in $(-1,1)$, equal to one near zero. Take $G(s)=\sqrt m\,\eta(s-\log m)f(m(s-\log m))$.

The center term is $\Lambda(m)$. For another integer in the support, set $z=\log(k/m)$ and $v=mz$. From $m(e^z-1)=k-m$ we have $|k-m-v|\le v^2/m$ and $|k-m|\le2|v|$. Since $\sin(\pi(k-m))=0$, the sine Lipschitz bound gives
$$
 |\operatorname{sinc}(\pi v)|\le |v|/m,\qquad
 |f(v)|\le \frac1{ma^4|v|^3}.
$$
[IntegerSampling.lean](../LegendreConjecture/IntegerSampling.lean) checks these inequalities. [SamplingLeakage.lean](../LegendreConjecture/SamplingLeakage.lean) proves a total arithmetic error at most $128\log m/(ma^4)$ for $m\ge3$ and $a>0$. The finite sample may use any set of positive integers containing $m$ in $|\log(k/m)|\le1$ and any taper of absolute value at most one with value one at $m$. For $ma^4>512$ the arithmetic sample passes the three-quarter-log threshold exactly at primes. The RH reconstruction uses [Fourier inversion](../LegendreConjecture/SamplingFourier.lean), a [localization estimate](../LegendreConjecture/SamplingLocalization.lean), and a [zero-tail bound](../LegendreConjecture/SamplingTruncation.lean). [IntegerReconstruction.lean](../LegendreConjecture/IntegerReconstruction.lean) adds the pole, trivial zeros and leakage errors.

For $|\tau|\le1/2$ write $R_\tau(z)=\eta(z)e^{\tau z}-1-\tau z$. Taylor's theorem and the linear tails give $|R_\tau^{(j)}(z)|\ll |z|^{2-j}$ for $j=0,1,2$ with the constant bound for $j=2$. Each of $f,f',f''$ is $O_a((1+|v|)^{-5})$. The function $f(v)R_\tau(v/m)$ and its first two derivatives therefore have $L^1$ norms $O_a(m^{-2})$. Two integrations by parts give
$$
 \int f(v)\eta(v/m)e^{\tau v/m}e^{iyv}\,dv
 = W(y)-i\tau W'(y)/m+O_a\left(m^{-2}(1+|y|)^{-2}\right).
$$
The pole term is $1+O_a(m^{-2})$ by taking $y=0$, $\tau=1/2$. The trivial-zero integral is $O_a(m^{-3})$ by support and integrability of $f$. At $\rho$ the prefactor after changing variables is $m^{\rho-1}$, of modulus at most one. With $y=\gamma/m$, $\tau=\beta-1/2$, the errors over **all** zeros sum to $O_a(\log m/m)$ by the unit-strip count $O(\log(2+|\gamma|))$. The main terms vanish outside the stated height. Pair conjugate zeros to obtain (1).

## 2. The full square interval

A prime has $\Lambda(m)/\log m=1$. Every composite has ratio at most $1/2$. Hence for all sufficiently large $n$,
$$
 \{m\in I_n\cap\mathbb N:D_m>(3/4)\log m\}
 =\{p\in I_n:p\text{ prime}\}.
$$
[SampledPrimeCount.lean](../LegendreConjecture/SampledPrimeCount.lean) proves the set equality under the pointwise error hypothesis $|D_m-\Lambda(m)|<(\log m)/4$. No prime-power list is needed for that threshold. Under RH, `reconstruction_error_of_rh` gives a constant $C_a>0$ and the error $C_a\log m/m$ for every $m\ge6$. The strict threshold therefore applies as soon as $m>4C_a$ in this range. The theorem does not give a numerical value for $C_a$.

There is also a single additive statistic. For $I_n=(n^2,(n+1)^2)$ let
$$
 A_n=\sum_{m\in I_n\cap\mathbb N}\frac{D_m}{\log m}
 -\sum_{\substack{p^j\in I_n\\p\ \mathrm{prime},\ j\ge2}}\frac1j.
$$
The second sum can be computed with primes at most $n$. By (1), $A_n$ equals the prime count up to $O_a(1/n)$, since there are $2n$ integers and $m>n^2$. Thus rounding to the nearest integer recovers the count eventually, and $A_n>1/2$ detects nonemptiness. The required height is at most $B(n+1)^2$. The earlier [finite-height test](13-finite-height-cosine-test.md) uses one common center. Here the zeros are reused across $2n$ centers.

**Experiment.** Run [check_integer_sampling.py](../scripts/check_integer_sampling.py) with the [SageMath zero archive](https://mirrors.mit.edu/sage/spkg/upstream/database_odlyzko_zeta/database_odlyzko_zeta-20061209.tar.bz2) as its argument. The script uses $a=\pi/8$, the critical-line expression and the first 100,001 tabulated ordinates. The threshold agreed with a sieve for every $2\le m\le15898$. The maximum absolute error after division by $\log m$ was about $0.4427$ at $2$, so the sufficient quarter-log bound fails there. For $100\le m\le15898$ the maximum was about $0.00719$ at $140$. This floating-point comparison certifies neither the zero data nor the asymptotic estimates.

## 3. Reducing the height with a local sieve

**Claim on paper.** One can also sample $\Lambda(m)$ with error $o(1)$ using the full nontrivial zeros up to height $O(m/\log m)$ and small primes up to $m^{1/5}$. The real-variable test below uses signed weights. Its intermediate terms can be exponentially large in $m^{1/5}/\log m$, so this is a statement about height with exact inputs. The experiment above tests only Section 1.

Put $R=\lfloor m^{1/5}\rfloor$, $U=R/\log R$, and take all integers $j$ with $0<|j|\le R$ for which $m+j$ has no prime divisor $\le R$. Denote this set by $\mathcal J$. Constructing it never calls for a primality decision about $m$ or any surviving neighbor.

**Sieve estimate.** For $2\le h\le R$ the number of surviving $j$ with $|j|\le h$ is $O(h/\log(2h))$. [SamplingSieveBound.lean](../LegendreConjecture/SamplingSieveBound.lean) proves the upper bound $32h/\log(2h)$ for $\log h\ge16$ and $m\ge h+2$ using the project's interval sieve. Here is another proof for large $h$. Let $Q=\lfloor h^{1/5}\rfloor$, $e(t)=e^{2\pi it}$ and form
$$
 G=\sum_{d\le Q}\frac{\mu^2(d)}{\varphi(d)},\qquad
 A(l)=\sum_{d\le Q}\frac{\mu(d)}{\varphi(d)}
 \sum_{\substack{1\le b\le d\\(b,d)=1}} e(bl/d).
$$
At a survivor $l=m+j$ the inner sum is $\mu(d)$ by inclusion-exclusion. Thus $A(l)=G$. Also $G\gg\log Q$, by bounding the harmonic sum through $Q$ using the decomposition of each integer into a square and a squarefree part. Over all $|l-m|\le h$ the expansion of $\sum |A(l)|^2$ gives a diagonal of at most $(2h+1)G$. Distinct reduced fractions are separated modulo one by at least $Q^{-2}$. The geometric sum for each such pair costs $O(Q^2)$, and the sum of absolute coefficients is at most $Q$. The off-diagonal contribution is $O(Q^4)$. Divide by $G^2$ to conclude.

For $j\in\mathcal J$ put $v_j=m\log(1+j/m)$. Define
$$
 P(v)=\prod_{j\in\mathcal J}(1-v^2/v_j^2),\qquad
 \Phi(v)=P(v)\operatorname{sinc}^{M}(16v/R),
$$
where $M$ is the next even integer above $C_0 U$ with $C_0$ a sufficiently large absolute constant. This kernel has $\Phi(0)=1$ and $\Phi(v_j)=0$ for every $j\in\mathcal J$.

Write $d=2|\mathcal J|\ll U$. Since $|v_j|\ge |j|/2$,
$$
 |P(v)|\le e^{C_1 U}\max(1,2|v|/R)^d .
$$
Indeed on $|v|\le R/2$ bound the log of the product by $\sum_{j\in\mathcal J}\log(1+R^2/j^2)$. For $|j|\le\sqrt R$ this costs $O(\sqrt R\log R)$. For larger $j$ group by $R/2^{l+1}<|j|\le R/2^l$ and use the sieve bound to sum $O((l+1)U/2^l)$. Outside the range use $1+v^2/v_j^2\le(2|v|/R)^2(1+R^2/(4v_j^2))$ in each factor. Consequently for $|v|\ge R/2$,
$$
 |\Phi(v)|\le e^{C_1 U}8^{-M}(2|v|/R)^{d-M}
 \le e^{-M}(2|v|/R)^{-4}
$$
by choice of $C_0$. In particular $\|\Phi\|_1\le e^{O(M)}$. Its Fourier transform is supported in $[-16M/R,16M/R]$. The sinc power transforms to a multiple of an $M$-fold box convolution, and differentiation through degree $d\le M-4$ preserves support. These derivatives exist by absolute integrability of the corresponding moments.

**Localization and truncation.** Let $\eta_M$ be the indicator of $[-1/2,1/2]$ convolved with $M$ uniform probability densities on $[-1/(4M),1/(4M)]$. It is supported in $[-3/4,3/4]$, between zero and one, and equals one on $[-1/4,1/4]$. Apply (2) to
$$
 G_m(s)=\sqrt m\,\eta_M(s-\log m)\Phi(m(s-\log m)).
$$
For large $M$ the compact test has at least two continuous derivatives, sufficient by smooth approximation and twice integrating by parts in the zero sum.

For $|\tau|\le1/2$ the angular transform of $\eta_M(z)e^{\tau z}$ at real $t$ has modulus at most
$$
 C\min(1,4M/|t|)^M.
$$
Use the product of the transforms of the tilted boxes. Each small box costs at most $e^{|\tau|/(4M)}$ times $\min(1,4M/|t|)$ by direct integration. In the variable $z=s-\log m$, the transform of $\Phi(mz)$ is supported in $[-b,b]$, $b=16mM/R$, with $L^1$ norm at most $e^{O(M)}$ by the support and supremum bounds. Hence for $|\gamma|>2b$ the zero integral in (2) has modulus at most
$$
 m\, e^{O(M)}(8M/|\gamma|)^M,
$$
including the prefactor $m^\beta\le m$. Summing over dyadic blocks by the zero count gives $O(m b\log(2b)e^{O(M)}(4M/b)^M)=o(m^{-2})$, since $4M/b=R/(4m)$. The cutoff $2b$ is $O(m/\log m)$.

**Recovery.** Compute the integral on the right of (2) and subtract the zero integrals through height $2b$. From this result subtract the known terms $\Lambda(k)G_m(\log k)/\sqrt k$ for $0<|k-m|\le R$ where $k$ is a power of a prime at most $R$. [SievedSampling.lean](../LegendreConjecture/SievedSampling.lean) verifies the finite cancellation identity, with each exponent search bounded by the base-two logarithm of the candidate. All remaining neighbors in that range either have zero von Mangoldt weight or are in the zero set of $\Phi$. For $|k-m|>R$ on the support, $|m\log(k/m)|>R/2$, so the total cost is $O(m\log m\,e^{-M})=o(m^{-2})$. Only the central $\Lambda(m)$ remains to within $o(m^{-2})$.

This gives an alternative finite-height reconstruction across the square interval with common height $O(n^2/\log n)$. It does not bound the signed zero sum in a direction that would force a prime. Its height bound alone gives no computational advantage over sieving.

**A tradeoff.** Alternatively take $R=\lfloor\log m\log\log m\rfloor$. Now $U\sim\log m$. With $C_0$ large enough, $m\log m\,e^{-M}=o(m^{-2})$ still holds and $4M/b=R/(4m)$ still makes the zero tail negligible. This gives height $O(m/\log\log m)$ with polynomial bounds on the absolute sizes of the terms. In either regime one must include the zero coordinates to adequate accuracy before applying a numerical threshold.
