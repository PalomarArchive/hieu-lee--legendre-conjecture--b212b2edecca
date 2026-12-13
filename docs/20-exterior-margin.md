# A signed margin from outside the square interval

Let $I_n=(n^2,(n+1)^2)$ and let $P_n$ count the primes in $I_n$. With $x=n^2+n+1/2$, $T=n+2$ and $w(t)=(1-\cos t)/(2\pi)$, set
$$
 Q_n=\int_0^{2\pi} w(t)\frac{1}{T}
       \sum_{0<\Im\rho\le tT}m_\rho\cos(\Im\rho\log x)\,dt,
 \qquad R_n=\frac{n(1/2-Q_n)}{\log(n+1)}.
$$
Here $m_\rho$ is the analytic multiplicity of a zeta zero. The [earlier criterion](19-positive-axis-formula.md#a-shrinking-margin) asked for $R_n\to+\infty$.

[ScaledAverage.lean](../LegendreConjecture/ScaledAverage.lean) proves the following.

* Unconditionally, $R_n\to+\infty$ off one set $E$ with $|E\cap[N,2N)|=O(\log^2 N)$. The proof takes $E=\{n:Q_n\ge1/4\}$ and uses the [dyadic energy estimate](18-dyadic-cancellation.md).
* Under RH, some $c>0$ satisfies $P_n\ge R_n+c n/\log^4 n$ for **every** sufficiently large $n$. In particular, $R_n\to-\infty$ as $n\to\infty$ through indices with $P_n=0$. This does not assert that infinitely many such indices exist.
* Under RH, the one-sided bound $Q_n\le 1/2+o(1/\log^3 n)$ would give eventual Legendre. In Lean the bound means that for each $\varepsilon>0$ we eventually have $Q_n\le1/2+\varepsilon/\log^3 n$.

The [checked specializations](../scripts/upstreams/checked/CriticalAverages.lean) supply RH. Neither the all-anchor limit nor the weaker upper bound has been proved. The limit would force at least $c n/\log^4 n$ primes per large interval, a growing lower bound. The exceptional count alone allows infinitely many isolated failures. A proof for all $n$ would also have to cover every index before the eventual estimate starts.

## Keeping the exterior terms

For a fixed smooth even bump $0\le\eta\le1$ supported on $[-1,1]$ with $\eta(0)=1$, write
$$
 u_m=T(\log m-\log x),\quad
 b_m=\frac{\Lambda(m)}{\sqrt m}\eta(u_m/T),\quad
 g(u)=\int_0^{2\pi} w(t)\frac{t}{\pi}\operatorname{sinc}(tu)\,dt.
$$
The sums below are finite by support. With $\operatorname{sinc}(y)=\sin(y)/y$ extended continuously, the [kernel identity](../LegendreConjecture/OneSidedKernel.lean) gives, for $|u|>1$,
$$
 g(u)=\frac{1-\cos(2\pi u)}{2\pi^2u^2(1-u^2)}\le0.
$$
[Integrating the discrepancy](../LegendreConjecture/FullCutoff.lean) in the [explicit formula](19-positive-axis-formula.md) gives under RH
$$
 1-2Q_n=\sum_m b_m g(u_m)+O_\eta(\log n/n).
$$
Discarding the exterior loses a quantitative saving. To recover it, we need mass at offsets where $g$ is strictly negative.

1. [Compress the cutoffs](../LegendreConjecture/BroadMass.lean) to $t/H$ with $H=D\log n$ for a sufficiently large constant $D$. The unit-band zero count gives a normalized cosine sum at most $1/8$ throughout this shorter window. The sharpening estimate applies with weight $w(t)/H\le 2t/H$, so multiplying it by $H$ still costs only $O(\log^2 n/n)$. The [compressed kernel](../LegendreConjecture/CompressedWindow.lean) is $g(u/H)/H$. Its upper bound $1/H$ and its exterior sign imply $\sum_{|u_m|\le H}b_m\ge H/2$.
2. The [sieve estimate](../LegendreConjecture/FrequencyMass.lean) bounds the mass in a unit bin by $2000$ and in a bin of width $10^{-6}$ by $0.002$. Remove $|u_m|\le1$ and all offsets within $1/2000000$ of an integer. Together these cost at most $4000+0.002(2H+5)$, leaving at least $H/4$ for large $H$.
3. On the remainder, the [sine bound](../LegendreConjecture/ExteriorKernel.lean) gives $g(u_m)\le-1/(10^{14}H^4)$. All other exterior terms are nonpositive, so the [exterior sum](../LegendreConjecture/ExteriorPenalty.lean) is at most $-1/(10^{15}H^3)$.

The interior $|u_m|\le1$ lies in $I_n$. There $g\le1$, and the proper-power budget divided by $n$ is $o(1/\log^3 n)$. Absorbing this and the sharpening error gives the [margin](../LegendreConjecture/ExteriorMargin.lean), for some $a>0$,
$$
 1+\frac{a}{\log^3 n}\le 2Q_n+\frac{1}{n}\sum_{p\in I_n}\log p.
$$
Bounding $\log p$ by $2\log(n+1)$ gives the stated count with $c=a/4$. The proof of this margin uses no abc estimate.

## A prime-only formulation of the limit

Define the signed sum
$$
 B_\eta(n)=\frac{n}{2\log(n+1)}\sum_{p\ \mathrm{prime}} b_p g(u_p).
$$
[PrimeBalance.lean](../LegendreConjecture/PrimeBalance.lean) proves $|R_n-B_\eta(n)|=O_\eta(1)$ under RH and the eventual bound of two proper prime powers per open square interval. The [checked abc specialization](../scripts/upstreams/checked/ABC.lean) supplies the latter bound.

Indeed each unit offset bin on the support meets at most twenty consecutive square cells, with a possible square endpoint in each cell. [Counting those endpoints separately](../LegendreConjecture/PowerBins.lean) gives nonprime mass $O(\log n/n)$ per bin. The [absolute kernel estimate](../LegendreConjecture/KernelMass.lean) sums these costs over the entire support. After scaling, both the nonprime contribution and the sharp-cutoff error are bounded.

Thus $R_n\to+\infty$ if and only if $B_\eta(n)\to+\infty$. The latter still requires the interior prime contribution to outweigh the entire negative exterior by a growing amount in these units.

The [pointwise estimate](21-pointwise-average.md) treats the weaker overshoot target directly. It uses a window of radius $D n\log n$ and requires no abc input.
