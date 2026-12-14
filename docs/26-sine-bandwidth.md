# A sine-weighted zero sum at shorter heights

Let $I_n=(n^2,(n+1)^2)$, $T=n+2$, and $V=n^2+n+1/2$. For $0<\beta<\pi$ put
$$
S_{\beta,n}=\frac1T\sum_{0<\gamma\le\beta T}
 m_\gamma\sin(\beta-\gamma/T)\cos(\gamma\log V).
$$
The sum counts positive ordinates of nontrivial zeta zeros with multiplicity. A zero at $\beta T$ has weight zero. This is `sineProbe β n` in Lean. Its cutoff $\beta T$ is shorter than the $2\pi T$ used for the [full-window average](21-pointwise-average.md).

## Prime mass under RH

Write $M_n=n^{-1}\sum_{p\in I_n}\log p$, with the sum over primes, and $c_4(\beta)=\tfrac12\sin\beta\,(4\beta/\pi-3)$. Under RH, for each fixed $0<\beta<\pi$ and each $\varepsilon>0$, all sufficiently large $n$ satisfy
$$
2S_{\beta,n}+M_n+\varepsilon\ \ge\ 2c_4(\beta).
$$
In particular, an empty $I_n$ forces $S_{\beta,n}\ge c_4(\beta)-\varepsilon$ eventually. The margin is positive for $3\pi/4<\beta<\pi$. At $\beta=5\pi/6$ the cutoff is $5/12$ of the full-window height and the empty-interval threshold is $1/12$.

An eventual pointwise bound $S_{\beta,n}\le c_4(\beta)-\delta$ for a fixed $\delta>0$ would give eventual Legendre and at least $\delta n/(2\log(n+1))$ primes in every sufficiently large $I_n$. Use the prime-mass inequality with $\varepsilon=\delta$, then bound each $\log p$ by $2\log(n+1)$. At $5\pi/6$, $\limsup_n S_{\beta,n}<1/12$ would supply such a saving. The pointwise estimate remains open. [`sineProbe_prime_mass`, `sineProbe_five_pi_div_six_lower_of_empty`, `eventually_legendre_of_sineProbe`, `sineProbe_prime_count_of_upper`](../LegendreConjecture/SineTransfer.lean)

The [separate upstream replay](../scripts/upstreams/checked/SineAverages.lean) specializes the prime-mass estimate, the empty-interval bound and the two pointwise implications using the pinned RH proof on Lean 4.34.1. The implications retain the eventual upper bound as a hypothesis. A proof for every positive index would also need a starting index for the tail that meets a verified prime prefix. The local kernel-checked prefix runs through $n=4096$. [Replay coverage](16-checked-inputs.md) · [Finite prime certificate](../LegendreConjecture/Basic.lean)

## Kernel and explicit formula

Use the angular Fourier convention $\widehat f(s)=\int_{\mathbb R} f(u)e^{-isu}\,du$. The weight $H_\beta(s)=\sin(\beta-|s|)$ on $|s|\le\beta$, extended by zero, has inverse transform
$$
g_\beta(u)
=\frac1\pi\int_0^\beta \sin(\beta-t)\cos(tu)\,dt
=\frac{\cos(\beta u)-\cos\beta}{\pi(1-u^2)}\qquad(u\ne\pm1).
$$
The integral supplies the removable values at $u=\pm1$. The kernel has $|g_\beta|\le1$, Lipschitz constant at most $4$, and $|g_\beta(u)|\le2/|u|^2$ for $|u|\ge2$. [`probeKernel` and its bounds](../LegendreConjecture/SineProbe.lean) · [`fourier_probeKernel`](../LegendreConjecture/SineExtremizer.lean)

Let $A_n(t)=T^{-1}\sum_{0<\gamma\le tT}m_\gamma\cos(\gamma\log V)$. Integrating each zero's cutoff indicator against $\cos(\beta-t)$ from $0$ to $\beta$ yields $S_{\beta,n}$. Integrating the corresponding box kernel $\sin(tu)/(\pi u)$ against the same weight yields $g_\beta(u)$ by exchanging the two integrals on $0\le s\le t\le\beta$. The constant pole limit integrates to $\sin\beta$.

For a fixed smooth bump $\eta$ as in the [positive-axis formula](19-positive-axis-formula.md), set $u_m=T\log(m/V)$ and $b_m=\Lambda(m)\eta(u_m/T)/\sqrt m$. Under RH the smooth explicit-formula residual vanishes. The sharp residual tends to zero for each fixed $t>0$ by the sharp-to-smooth comparison with weight $\min(1,2t)$. The pole, trivial-zero term and smooth-to-sharp zero error give a common bound for the sharp residual down to $t=0$. Dominated convergence applies to the signed cosine weight and gives
$$
\sin\beta-2S_{\beta,n}=\sum_{m\in\mathrm{primeTerms}(n)} b_m g_\beta(u_m)+o(1).
$$
The finite sum includes prime powers and uses the entire bump support. The integrated error tends to zero at each fixed bandwidth. [`sineResidual_integral_tendsto`](../LegendreConjecture/SineResidual.lean) · [`sineProbe_eq_integral` and `sineProbe_formula`](../LegendreConjecture/SineSignal.lean)

## Exterior leakage and the sieve

Put $P=2\pi/\beta>2$. Poisson summation gives $\sum_{k\in\mathbb Z}g_\beta(x+kP)=\sin\beta/P$. The series converges absolutely by quadratic decay. In the angular convention its Fourier coefficients are $H_\beta(j\beta)/P$, which vanish at every nonzero integer $j$, including the endpoints $j=\pm1$. For $|u|>1$, the quotient formula gives positivity precisely on the open strips
$$
E_P=\bigcup_{k\in\mathbb Z}(1+kP,P-1+kP).
$$
Thus integrating the period sum over $[1,P-1]$ gives the exact leakage
$$
\int_{|u|>1}(g_\beta(u))_+\,du
=(1-\beta/\pi)\sin\beta,
\qquad x_+=\max(x,0).
$$
The strip endpoints can be included in integrals since they have measure zero. Integrating the period sum over a full period gives $\int g_\beta=\sin\beta$. [`probeKernel_period`](../LegendreConjecture/SinePeriod.lean) · [`probeKernel_leakage` and `probeKernel_integral`](../LegendreConjecture/SineLeakage.lean)

For fixed $D\ge2$ and $w>0$, the total $b_m$ in any width-$w$ bin inside $|u_m|\le D$ is at most $4w+\varepsilon$ eventually, uniformly over bin positions and subsets of the bin. On bounded offsets the bin has length at most $nw+O(1)$ in the integer coordinate, and the weight of a prime is at most $(2+o(1))\log n/n$. For an integer interval of length $L$ above $R=\lfloor\sqrt n\rfloor$, the harmonic sieve bounds the prime count by $L/G+4R^2/G^2$ with $G=\sum_{j\le R}1/j\ge\tfrac12\log n$. The first term produces $4w$, and the sieve remainder and proper prime-power mass tend to zero. [Harmonic sieve](../LegendreConjecture/HarmonicSieve.lean) · [`probe_bin_mass`](../LegendreConjecture/SineDensity.lean)

The exterior estimate takes the positive part of the kernel. On a fixed compact window, averaging forward bins on the right and backward bins on the left compares that weighted sum to the integral with a Lipschitz error. Outside the window, the uniform unit-bin mass bound and quadratic kernel decay give a tail $O(1/D)$. Consequently the signed exterior sum is at most $4(1-\beta/\pi)\sin\beta+\varepsilon$ eventually. Every term with $|u_m|\le1$ lies in $I_n$. Only this direction of inclusion is needed. Since $g_\beta\le1$ and $b_m\le\Lambda(m)/n$ there, its contribution is at most $M_n+o(1)$ by the proper prime-power budget. Subtracting the exterior cost from the pole mass gives $\sin\beta\,(4\beta/\pi-3)$. [`probe_exterior_le`](../LegendreConjecture/SineDomination.lean) · [`squarePrimePowerBudget_isLittleO`](../LegendreConjecture/Frontier/SquarePsi.lean#L80) · [Prime-mass transfer](../LegendreConjecture/SineTransfer.lean)

As an application of the external [short-interval hypothesis](../LegendreConjecture/IwaniecBins.lean), Iwaniec's short-interval estimate gives the limiting bin cap $B=36/11$ in place of $4$. For each $b>36/11$, apply the estimate on intervals of length $x^\theta$ with fixed $\theta<1/2$ sufficiently close to $1/2$. These cover each fixed-width offset bin with $o(n)$ excess length. Take the large-$n$ limit before sending $b$ down to $36/11$. The same leakage calculation gives the threshold $c_B(\beta)=\tfrac12\sin\beta[1-B(1-\beta/\pi)]$, with $c_{36/11}(5\pi/6)=5/44$. The original prime-mass theorem uses $B=4$. [IwaniecLogBins.lean](../LegendreConjecture/IwaniecLogBins.lean) proves the logarithmic bin transfer and [IwaniecSine.lean](../LegendreConjecture/IwaniecSine.lean) proves the $5/44$ lower threshold under RH and the stated short-interval hypothesis. [Iwaniec, Theorem 14](https://doi.org/10.2969/jmsj/03410095) · [Carneiro, Milinovich and Soundararajan, §1.2 and §5.2.2](https://arxiv.org/pdf/1708.04122) · [Short-interval density transfer](21-pointwise-average.md#using-the-stronger-short-interval-estimate)

## Sharpness in the capped-density model

For real $f\in L^1(\mathbb R)$ with angular Fourier support in $[-\beta,\beta]$, continuity gives $\widehat f(\pm\beta)=0$. Its $P$-periodization lies in $L^1$ on the circle and all its nonzero Fourier coefficients vanish. Therefore the periodization equals $P^{-1}\int f$ almost everywhere and
$$
\int_{|u|>1} f_+(u)\,du\ \ge\ \int_{E_P}f(u)\,du
=(1-2/P)\int f.
$$
Lean states the strip identity and leakage inequality with Fourier bandwidth at most $1/P$ in Mathlib's $e^{-2\pi i u\xi}$ convention. The proof reduces to vanishing at the nonzero lattice frequencies $k/P$. The kernel attains the minimum at mass $\sin\beta$, so $g_\beta/\sin\beta$ minimizes leakage among mass-one integrable tests of this bandwidth. [`integral_exteriorStrips_of_bandlimit` and `exterior_leakage_ge_of_bandlimit`](../LegendreConjecture/SineOptimality.lean) · [`probeKernel_exterior_leakage_isLeast`](../LegendreConjecture/SineExtremizer.lean)

In the model $0\le\rho\le B$ with a hole on $[-1,1]$, the largest $\int f\rho$ for a fixed test is $B\int_{|u|>1} f_+$, attained by putting density $B$ on the positive exterior of $f$. For mass-one tests the best guaranteed deficit $\int f(1-\rho)$ is therefore $1-B(1-\beta/\pi)$. For $B>1$ the same worst value can be approached with mean-one densities by setting the density to one outside increasingly large compact windows.

There exists a density with the hole that matches Lebesgue measure on all integrable tests of this bandwidth if and only if $B(1-\beta/\pi)\ge1$. The test $g_\beta$ gives necessity. The strip identity gives sufficiency with $\rho=(1-\beta/\pi)^{-1}\mathbf 1_{E_P}$, which has period mean one. For $B=4$ a strictly positive guarantee starts at $\beta>3\pi/4$. At equality $P=8/3$, the density is $4\mathbf 1_{E_P}$, up to strip endpoints, and the same density works for all smaller bandwidths. The obstruction is for the capped continuum model with integrable bandlimited tests. Its endpoint argument uses Fourier continuity, and the first Fourier line of the periodic density is at the boundary bandwidth. [`exists_capped_gap_density_iff`](../LegendreConjecture/SineGapModel.lean)

## Energy and finite checks

Unconditionally, Lean bounds $\sum_{N\le n<2N}S_{\beta_n,n}^2=O(\log^2 N)$ uniformly over choices $\beta_n\in[0,\pi]$ at each anchor. Cauchy–Schwarz in the cutoff integral bounds each square by $\beta_n\int_0^{\beta_n} A_n(t)^2\,dt$. Changing to the physical height and integrating the common-height [anchor energy](18-dyadic-cancellation.md) gives the estimate. Under RH this yields $O_\beta(\log^2 N)$ empty intervals per dyadic block at any fixed $3\pi/4<\beta<\pi$. The estimate allows isolated exceptions. A pointwise upper bound needs control of the full phase at each center. For example, writing $Y=n+1/2$ gives $\log V=2\log Y+O(T^{-2})$, so the sine sum measures a weighted second harmonic at $Y$ up to $O(\log T/T)$. A small first harmonic alone leaves that second harmonic uncontrolled. [`sineProbe_energy_log_sq` and `sineProbe_exception_count`](../LegendreConjecture/SineEnergy.lean) · [Pair-correlation criterion for the full window](25-pair-correlation.md)

The [floating-point checker](../scripts/check_sine_probe.py) uses Python 3.11+ and NumPy. Pass it the [SageMath Odlyzko archive](https://mirrors.mit.edu/sage/spkg/upstream/database_odlyzko_zeta/database_odlyzko_zeta-20061209.tar.bz2).

```sh
python3 scripts/check_sine_probe.py database_odlyzko_zeta-20061209.tar.bz2
```

The script pins the archive by SHA-256 and compares the direct weighted sum at $5\pi/6$ with integration of the cumulative cosine sum at selected anchors using the same ordinates. It scans $1\le n\le8192$ and six larger samples through $400000$. The run found 23 sampled values at least $1/12$, with maximum $0.178126497394$ at $n=14$. The numerical comparison covers those sampled indices. The prime prefix comes from direct primality checking, and the eventual zero bound remains an analytic input.

## Relation to the literature

- Logan's eventually negative extremal, after dilation and normalization, is the endpoint $g_\pi(u)=2\cos^2(\pi u/2)/(\pi(1-u^2))$. Its integral is zero. Logan's problem optimizes the last-positive radius under a Fourier positivity condition. Here the objective is the exterior positive integral of a mass-one function at fixed bandwidth. [Logan](https://doi.org/10.1137/0514023) · [Gorbachev, Ivanov and Tikhonov](https://arxiv.org/abs/1904.11328)
- The Selberg interval minorant imposes pointwise minorization of $\mathbf 1_{[-1,1]}$, with positive integral possible only for angular bandwidth greater than $\pi$. The density model prices positive exterior values by the cap $B$. [Carruth, Elkies, Gonçalves and Kelly, §1 and Appendix](https://arxiv.org/pdf/1702.04579)
- The numerator of the $C^+(B)$ problem of Carneiro, Milinovich and Soundararajan is the same leakage functional after Fourier duality. Their normalization is an $L^1$ norm on the zero side, and their RH gap application is at scale $\sqrt{x}\log x$. Their example $H(x)=\cos(2\pi x)/(1-16x^2)$ satisfies $H(u/4)=\pi g_{\pi/2}(u)$. [Carneiro, Milinovich and Soundararajan, (1.3), (1.7) and §1.2](https://arxiv.org/pdf/1708.04122)
