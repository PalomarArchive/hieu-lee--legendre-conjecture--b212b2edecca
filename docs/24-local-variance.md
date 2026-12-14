# Local variance and primes between consecutive squares

The full conjecture remains open here. The two tests on this page have different conclusions. A numerical bound valid from an explicit starting index would cover every square interval. A limit statement with an unspecified starting index gives eventual existence.

## A threshold that includes the finite range

Let $\psi(x)=\sum_{m\le x}\Lambda(m)$ and write
$$
J_n=\int_{n^2}^{n^2+n}\big(\psi(x+n)-\psi(x)-n\big)^2\,dx.
$$
[LocalVariance.lean](../LegendreConjecture/LocalVariance.lean) proves the following implications without using RH.

* If $J_n\le (24/25)n^3$ for every $n>4096$, then Legendre holds for every positive integer.
* If $J_n=o(n^3)$, then Legendre holds for all sufficiently large integers.

For integer $n$, the integrand is constant on each half-open unit interval. The exact conversion to a sum in Lean uses $n$ integer centers $n^2,\ldots,n^2+n-1$. Each window ends strictly before the next square. [ShortMoments.lean](../LegendreConjecture/ShortMoments.lean) also treats the center $n^2+n$, which has no effect on this integral.

Suppose the interval contains no primes. The [proper-power budget](../LegendreConjecture/Frontier/SquarePsi.lean) bounds every increment by
$$
D_n=\sum_{\substack{3\le r\le\lfloor\log_2 B\rfloor\\r\ {\rm prime}}}\frac{\log B}{r},
\qquad B=n^2+2n.
$$
For $2^k\le n<2^{k+1}$, one has $B=(n+1)^2-1<2^{2k+2}$. There are at most $k$ odd prime exponents below $2k+2$. Each term is at most $2(k+1)\log(2)/3$. Since $\log 2<7/10$,
$$
D_n\le \frac{7k(k+1)}{15}\le\frac{2^k}{50}\le\frac{n}{50}
\quad(k\ge12).
$$
The middle inequality holds at $k=12$ and follows by induction since the quadratic grows by a factor less than two. Thus an empty interval forces $J_n\ge n(49n/50)^2=0.9604 n^3$. This contradicts the proposed bound $0.96 n^3$. The [verified prefix](../LegendreConjecture/Frontier/FiniteChecks.lean) handles the remaining indices.

## How much precision matters

For $V(X,h)=\int_1^X(\psi(x+h)-\psi(x)-h)^2\,dx$ there is an exact identity
$$
J_n=V(n^2+n,n)-V(n^2,n).
$$
[Chan, introduction, assertion (a)](https://arxiv.org/pdf/math/0206292#page=2) records the conjectural two-term formula
$$
V(X,h)=hX\big(\log(X/h)+b\big)+o(hX),\qquad b=-\gamma_{\rm Euler}-\log(2\pi).
$$
The Lean theorem `eventual_of_diagonal_asymptotic` needs this precision only at integer $X$ and $h=\lfloor\sqrt X\rfloor$. It permits any fixed real $b$. At both endpoints the floor equals $n$. The difference of the main terms divided by $n^3$ is
$$
\frac{\log n+b}{n}+\left(1+\frac1n\right)\log\left(1+\frac1n\right)\longrightarrow 0.
$$
Each error is $o(n^3)$, which proves the second implication's premise. A leading equivalent at scale $n^3\log n$ allows an error as large as the contribution of one empty interval. This is consistent with the [deletion barrier](22-extra-hypotheses.md).

For the full conjecture, `legendre_of_two_endpoints` accepts just the following one-sided bounds with a common constant $b$ at every $n>4096$.
$$
V(n^2,n)\ge n^3(\log n+b-0.48),\qquad
V(n^2+n,n)\le n^3(\log n+b+0.48).
$$
Subtracting gives the required bound. The asymptotic does not specify a threshold of $4096$.

## How the ratios preprint enters

Gou, Wang and Xu, [*Landau’s problems through ratios of L-functions*](https://arxiv.org/html/2611.18825v1), §5.3, define $J(X,h)$ with the integral from $X$ to $X+h$. Here $J_n=J(n^2,n)$. Under RH and a uniform estimate for zeta ratios, their Proposition A.4 derives $J(X,h)=o(h^3)$ for $h\asymp\sqrt X$. Theorem 1.3 uses a stronger estimate with a power saving.

Specifically, Proposition A.4 assumes that the error in (5.2) is $o_A(H)$ for every fixed $A>0$, uniformly for $|r|\le A\log H$, $|u|,|v|\le1/100$. Its integral is
$$
\int_H^{2H}\frac{\zeta(d+it+u)\zeta(d-it+ir+v)}
{\zeta(d+it)\zeta(d-it+ir)}\,dt,
\qquad d=\tfrac12+1/\log H.
$$
The error is relative to the two main terms specified in that paper. The [separate RH proof](16-checked-inputs.md) supplies the zero locations. The zeta-ratios estimate remains conjectural. The local variance implications do not import Proposition A.4. A separate [pair-correlation criterion](25-pair-correlation.md) uses the specific Gaussian kernel of §5 at a finite list of heights for each square.
