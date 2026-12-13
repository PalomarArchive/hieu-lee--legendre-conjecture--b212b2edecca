# Moving a square gap into a tensor prime-counting band

The [OpenAI ERH proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1619-L1700) amplifies an excess of prime weight over logarithmic length. A missing interval gives a deficit. This note converts the sign, then exhibits an obstruction to using the converted excess alone. The analytic arguments assume RH throughout.

## The scale in Lean

The [upstream scale definitions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean#L29-L68) use $X=m^2b^{100}$, $b\ge2$, and require an excess of $b/m$. If $y\in(n^2,(n+1)^2)$ reaches their fundamental band, then $s\le b$ and $sy/X\ge1/b$, so $y\ge m^2b^{98}$. Consequently $n\ge mb^{49}$, and even the entire missing logarithmic length satisfies
$$
 2\log(1+1/n)\le \frac2{b^{50}}\frac bm.
$$
The bound on $n$ is sharp for these two containment conditions. Also, if disjoint translates of a gap each intersect a fixed log-domain of length $\log q$ in measure at least $\alpha$, then their number is at most $(\log q)/\alpha$. [TensorScale.lean](../LegendreConjecture/TensorScale.lean) proves both finite constraints, including disjointness at shifts separated by the gap width. It does not assume that the full tensor construction exists at equality.

## A positive excess from a missing interval

For this construction take $X=n(n+1)$, $w=\log(1+1/n)$, so the square interval has log coordinates $(-w,w)$ about $X$. For a log-set $A$ write
$$
 \nu_X(A)=\sum_{\log(p/X)\in A}(1/p-1/p^2)\log p-|A|.
$$
Fix a prime $q>e^2$, $B=[-\log(q)/2,\log(q)/2)$ and choose $Q=q^k\in[\log^8 X,q\log^8 X)$. A set
$$
 E=A\ \cup\ ((B\setminus A)+\log Q),\qquad A\subset B,
$$
is a fundamental domain modulo $\log q$ because each representative is retained or moved by an integer number of periods. For boundedly many component intervals in the lifted part the total discrepancy is $O(\log^2(QX)/\sqrt{QX})=o(X^{-1/2})$ uniformly after bounded log shifts, by partial summation of the RH estimate for $\theta$.

Set $a=3/5$, choose $r$ uniformly in $[0,a]$, and take $A_r=[-r,r]\setminus(-w,w)$. Assume the square interval is empty of primes. Averaging over $r$ gives the triangular weight $\phi(v)=(1-|v|/a)_+$. Removing the gap increases the mean discrepancy by $2w-w^2/a$.

To bound the starting discrepancy apply the log-coordinate explicit formula to $\phi(\log(t/X))/t$ against $d\psi(t)$. The pole yields the triangular area. Each zero contributes in absolute value at most
$$
 X^{-1/2}\left|\frac{2\cosh(a(\rho-1))-2}{a(\rho-1)^2}\right|.
$$
The [reciprocal zero sum](https://www.imperial.ac.uk/media/imperial-college/research-centres-and-groups/theoretical-physics/msc/dissertations/2009/Nicolas-Robles-Thesis.pdf#page=38) gives $\sum_\rho|1-\rho|^{-2}=2+\gamma_{\rm E}-\log(4\pi)$ on RH. The total cost in units of $X^{-1/2}$ is at most $(2\cosh(a/2)+2)(2+\gamma_{\rm E}-\log(4\pi))/a<0.315$. Prime squares cost
$$
 \frac12\int_{-a}^{a}e^{-v/2}\phi(v)\,dv+o(1)
 =4(\cosh(a/2)-1)/a+o(1)<0.303+o(1)
$$
by the prime number theorem. Higher powers, the trivial zeros and the $1/p^2$ correction contribute $o(1)$ in these units by counting powers and using the compact support.

Thus some $r>w$ gives $\sqrt X\,\nu_X(A_r)>1.382+o(1)$. Enlarge each arm by $\epsilon w$ on each end, $\epsilon=1/20$. Every translate through $|\log s|\le\epsilon w$ then contains the original arms at an extra length cost of $4\epsilon w$. Lifting the complement as above gives
$$
 \nu_X(E-\log s)>1.18/\sqrt X
 \qquad (|\log s|\le w/20)
$$
for large $n$. Endpoint conventions cost $O(\log X/X)$. Trimming by $o(X^{-1/2})$ can be accommodated by enlarging the arms by that additional margin first.

## Why narrowing the dilation band cannot suffice

There are arbitrarily large square centers of the same form with an excess larger than **any fixed multiple** of $X^{-1/2}$ for the same family of sets and shifts, with no hypothesis on primes in the square interval.

Indeed [Littlewood's oscillation theorem, (1.6)](https://eprints.maths.manchester.ac.uk/1524/1/MSCLee.pdf#page=14) gives $\theta(y)-y=\Omega_+(\sqrt y\log\log\log y)$ since $\psi-\theta=O(\sqrt y)$. Regard $\nu$ as the corresponding signed measure on positive $t$, with continuous term $-dt/t$. On $(y/e,y]$,
$$
 \int t\,d\nu(t)=\theta(y)-\theta(y/e)-(y-y/e)-\sum_{y/e<p\le y}\log p/p.
$$
Writing $t=y/e+\int_{y/e}^t du$ bounds this integral above by $y\sup_{y/e\le u\le y}\nu((u,y])$. If this supremum were $o(\log\log\log y/\sqrt y)$, summing over the blocks with endpoints $y/e^k$ would contradict the positive oscillation. The geometric series converges and the prime correction is $O(\log y)$ over all blocks.

Along a sequence the supremum therefore has size at least a positive constant times $\log\log\log y/\sqrt y$. Center such an interval in log coordinates and round its geometric center to the nearest $n(n+1)$. This moves endpoints by $O(\sqrt y)$ in ordinary coordinates. By Brun–Titchmarsh, rounding and removing $(-w,w)$ cost only $O(1/\sqrt y)$ in weighted discrepancy. The radius is at most $1/2$, and must exceed $w$ for large terms of this sequence. The same enlargement and lift retain the growing excess uniformly on $|\log s|\le w/20$.

Consequently a bound at the required scale on this class of unsigned excesses is false. This obstruction concerns the proposed adaptation. The [upstream arithmetic bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Statement.lean#L24-L33) uses different hypotheses. A comparison between two sets agreeing away from the gap could cancel the broad fluctuation, but would need a new relative estimate.
