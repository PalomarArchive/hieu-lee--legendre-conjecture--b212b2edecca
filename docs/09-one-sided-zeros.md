# A one-sided zero-sum test for empty square intervals

The argument below gives a sufficient condition for Legendre under RH. A uniform estimate for the exceptional heights remains open. The [uniform window estimates](11-moving-zero-windows.md#what-lean-proves) now supply the mean-square step given a two-sided explicit-formula error at most one. The [low-cutoff bound](../LegendreConjecture/LowCutoffCost.lean) uses the eventual mass bound on bins of any fixed width.

## Statement

Use the center from [Paper 17, lines 559–605](../papers/17-square-anchored-semiprime-collapse.tex#L559). Write
$$
 x=n^2+n+\tfrac12,\qquad T=n+2,\qquad
 C_n(V)=\sum_{0<\gamma\le V}\cos(\gamma\log x).
$$
Here the positive ordinates of nontrivial zeta zeros are counted with multiplicities. Put $d=1/2,\ B=2\pi$ and
$$
 E_n=\{t\in[d,B]: C_n(tT)>0.157\,tT\}.
$$

**Claim under RH.** There is an absolute $b>0$ such that every sufficiently large $n$ with no prime in $I_n=(n^2,(n+1)^2)$ satisfies $|E_n|\ge b$, with ordinary Lebesgue measure. Thus the uniform estimate $|E_n|=o(1)$ as $n\to\infty$ suffices for eventual Legendre. An effective onset and the remaining finite range would still be needed for the full conjecture.

The zero-sum criterion in Paper 17 requires a modulus bound at every cutoff in a growing range of ratios. Here a negative real part is harmless, there is no constraint on the imaginary part, and a set of cutoffs of vanishing relative measure can be discarded **for each anchor**. Exceptional anchors cannot be discarded. [Ford, Soundararajan and Zaharescu, Conjecture 3](https://arxiv.org/pdf/0805.2745#page=3) would more than suffice.

## What the December releases give

OpenAI's [December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026) changes the available RH input. Its [short-interval corollary](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L11479-L11569) over the rationals has an error $O_w(\sqrt X(1+\log(X/h)))$. At $X=n^2,\ h=2n+1$ the main term for a weight of integral one is $2n+1$, and the error bound is $O_w(n\log n)$. The proof sums the absolute values of the individual zero contributions. Retaining their signs motivates (1).

There is also a scale mismatch in trying to feed one gap into the [tensor argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1619-L1700). A missing interval has logarithmic length $\log(1+h/X)\sim 2/\sqrt X$. Even if that entire deficit could be turned into positive excess, the regular-data hypothesis asks for excess at least $m^{-1+\xi}$ with $m\asymp X^{1/2-\delta}$ and fixed $\delta,\xi>0$. This is asymptotically larger, and the same set must work over many dilations.

In Lichtman's polynomial setting, two descriptions of the same progression difference give separate bounds for the sizes and total multiplicities of the surviving Frobenius eigenvalues. Over the integers, locating zeta zeros still leaves the signs of many terms uncontrolled. The comparison here uses a prime-side bound on the mean square to control the contribution of rare large values of the cosine sum. It does not transplant the algebraic geometry.

[Schanuel's conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex) gives algebraic independence of the logarithms of any fixed finite set of distinct primes. Unique factorization gives their rational linear independence, and exponentiation gives rational numbers. The desired estimate concerns near-alignment of phases involving the zero ordinates. Even a finite list of rationally independent frequencies admits arbitrarily close simultaneous returns modulo $2\pi$ by Dirichlet approximation. Algebraic independence alone gives no bound here on how often the phases align at the prescribed square centers.

## 1. A local explicit formula for sharp cutoffs

Fix an even smooth function $\eta$ supported inside $(-1,1)$, with $0\le\eta\le1$ and $\eta(0)=1$. Set $L=\log x,\ u_m=T(\log m-L)$ and $b_m=\Lambda(m)\eta(u_m/T)/\sqrt m$. Uniformly on $d\le t\le B$,
$$
 \frac{2C_n(tT)}T
 =1-\sum_m b_m\,\frac{\sin(tu_m)}{\pi u_m}+o(1). \tag{1}
$$
To see this, use the explicit formula on the positive log axis with
$$
 F(s)=\eta(s-L)\frac{\sin(tT(s-L))}{\pi T(s-L)}.
$$
In this normalization, the sum over both signs of the zeros of
$\int F(s)e^{i\gamma s}\,ds$ equals
$$
 \int F(s)\left(e^{s/2}-\frac{e^{-s/2}}{e^{2s}-1}\right)ds
    -\sum_m\frac{\Lambda(m)}{\sqrt m}F(\log m).
$$
This is the log-coordinate form of [Guinand–Weil, Lemma 6](https://arxiv.org/pdf/1708.04122#page=17), or follows by shifting the Mellin integral for $-\zeta'/\zeta$. The trivial zeros give the geometric series in the integral. The pole term is $(\sqrt{x}/T)(1+o(1))=1+o(1)$ by Fourier inversion of $\eta(v)e^{v/2}$ up to frequency $tT\ge T/2$. The trivial zeros cost $o(1)$.

With $\widehat\eta(y)=\int\eta(v)e^{iyv}dv$, each zero contributes $e^{i\gamma L}/T$ times the indicator of $[-tT,tT]$ convolved with $\widehat\eta/(2\pi)$ at $\gamma$. Replacing this convolution by the sharp indicator costs $O(\log(2T)/T)$ in total. Indeed the pointwise error before division by $T$ is $O_A((1+||\gamma|-tT|)^{-A})$ for any fixed $A$, and every unit strip contains $O(\log(2+|\gamma|))$ zeros. This includes a cutoff at an ordinate. Pair the signs to obtain (1).

## 2. A uniform bound that allows exceptional cutoffs

For each fixed bounded interval $J$ of positive length,
$$
 \limsup_{n\to\infty}\sum_{u_m\in J}b_m\le4|J|,
 \qquad \sup_{n\ge2,\,j\in\mathbb Z}\sum_{j\le u_m<j+1} b_m<\infty. \tag{2}
$$
A fixed $J$ corresponds to length $(1+o(1))n|J|$ at $x$. The [Montgomery–Vaughan Brun–Titchmarsh bound](https://arxiv.org/pdf/2107.14468#page=7) gives at most $2h/\log h$ primes in length $h$. Each contributes at most $(2+o(1))\log n/n$. For a moving unit interval meeting the support, the location stays comparable to $n^2$ and the full length comparable to $n$. For each exponent $k\ge2$, consecutive integer $k$-th powers there are separated by $\gg n$, so all proper powers together cost $O(\log^2 n/n)$ per unit interval.

Consequently
$$
 \int_d^B |C_n(tT)/T|^2dt=O(1). \tag{3}
$$
The terms with $|u_m|\le1$ in (1) are bounded directly. For the rest, write the sine sum as an imaginary part of an exponential sum with coefficients $b_m/(\pi u_m)$. Their absolute masses $a_j$ in the unit bins are $O(1/(1+|j|))$. Majorize the integration interval by a fixed nonnegative smooth compactly supported function. Expanding the square and using decay of its Fourier transform costs at most a constant times
$\sum_{j,k}a_ja_k/(1+|j-k|)^2=O(1)$ by Cauchy–Schwarz for each difference. This bound uses no cancellation between primes.

## 3. The sign and the cost of excluding low cutoffs

Put $f(t)=(1-\cos t)/(2\pi)$ for $0\le t\le B$. It is nonnegative, integrates to one, and $\int_0^B tf(t)dt=\pi$. Direct integration gives
$$
 g(u)=\int_0^B f(t)\frac{\sin(tu)}{\pi u}dt
 =\frac{(\sin(\pi u)/(\pi u))^2}{1-u^2}.
$$
Use continuous values at $0,\pm1$. In particular $g(u)\le0$ outside $[-1,1]$. If $|u_m|<1$ then $m\in I_n$. Indeed $T\log((n+1)^2/x)\ge T(n+1/2)/(n+1)^2\ge1$, and the lower log distance is larger. Thus on a sequence of empty intervals $\sum_m b_m g(u_m)\le o(1)$ from the proper-power estimate.

Let $\ell(u)=\int_0^d f(t)\sin(tu)/(\pi u)\,dt$. It is even and nonnegative for $|u|\le\pi/d$. Integration by parts, using $f'\ge0$ up to $d$, gives
$$
 \ell(u)\ge -\frac{f(d)(1+\cos(du))}{\pi u^2}.
$$
Also $\int_\pi^\infty\cos v\,dv/v^2=2\int_\pi^\infty\sin v\,dv/v^3\le0$ by pairing successive half-periods. Hence
$$
 \int_{\mathbb R}(-\ell)_+\,du\le 2d f(d)/\pi^2,\qquad
 \limsup_n\sum_m b_m(-\ell(u_m))_+\le 8d f(d)/\pi^2 .
$$
The last passage uses (2) on fixed partitions of compact intervals and the uniform unit-bin bound for the summable tails.

## 4. Forced positive bias

Integrate (1) against $f$ over $[d,B]$. Along empty intervals it yields
$$
 \int_d^B f(t)\frac{2C_n(tT)}Tdt
 \ \ge\ 1-\frac{d-\sin d}{2\pi}-\frac{8df(d)}{\pi^2}-o(1).
$$
Off $E_n$ the contribution is at most $2\pi\cdot0.157$. The rest is $O(\sqrt{|E_n|})$ by (3). The margin is strictly positive since
$$
 2\pi\cdot0.157+\frac{d-\sin d}{2\pi}+\frac{8df(d)}{\pi^2}
 \le 2\pi\cdot0.157+\frac1{96\pi}+\frac1{4\pi^3}<0.999 .
$$
This proves the claim. Dropping the low-cutoff exclusion altogether gives a limiting threshold $1/(2\pi)$ for the full range, with any fixed strict slack, by first choosing $d>0$ sufficiently small.

## What is still needed

A concrete sufficient target is
$$
 \int_{1/2}^{2\pi} \left(C_n(tT)/T-0.157t\right)_+\,dt=o(1)
$$
uniformly in the integer anchor. It follows from $|E_n|=o(1)$ and (3), and the same weighted contradiction works directly with this integral. Even a sufficiently small constant upper bound would do. The $O(1)$ in (3) alone gives no such conclusion. Averaging over anchors would leave the possibility of isolated empty intervals.

[OpenAI's family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) supplies the RH input at the level of its Lean statement. [Sutherland's verification report](https://math.mit.edu/~drew/erh/) describes the independent replays. Neither checks this argument. [Lichtman's paper](https://github.com/primitiveprime/TwinGoldFqt/blob/67d6ad6bf08ec995e388916cc9f79ba55e717019/TwinGoldFqt.pdf) works over polynomial rings. Its finite Frobenius trace argument does not supply this bound.

## What Lean checks

[OneSidedZeros.lean](../LegendreConjecture/OneSidedZeros.lean) uses $A_n(t)=C_n(tT)/T$. The window is open at the lower endpoint, which has measure zero. Lean checks the kernel bounds, the sublinear contribution from proper prime powers, and the integral argument. The three inputs grouped in `AnchorEstimates` are a uniform bound $K$ in (3), the lower direction of (1) with loss $1/4000$, and the weighted negative part of the low kernel bounded by $4f(1/2)/\pi^2+1/4000$. [ExceptionalTransfer.lean](../LegendreConjecture/ExceptionalTransfer.lean) supplies the first two estimates eventually if the smooth discrepancy has absolute value at most $1/8000$ on the window. The [smooth explicit formula](19-positive-axis-formula.md) proves that this discrepancy vanishes under RH for $n\ge4$. [OneSidedTransfer.lean](../LegendreConjecture/OneSidedTransfer.lean) combines these facts with the aggregate estimate. Under RH, an empty interval eventually forces $|E_n|>1/510000000^2$. Proving a uniform upper bound of $1/510000000^2$ remains open.

The [full-window argument](18-dyadic-cancellation.md) avoids this last estimate. It also proves unconditionally that only $O(\log^4 N)$ anchors per dyadic block can have even one exceptional cutoff in the original test. The sharper count for the signed average has exponent two. The quantifier over every sufficiently large anchor remains essential.

With the proper-power contribution bounded by $1/4000$, the formal lower bound for an empty interval is
$$
 |E_n|>\left(\frac{1}{4000(1+(2/\pi)\sqrt K)}\right)^2 .
$$
An eventual measure limit of zero therefore suffices for the eventual statement. The all-index theorem requires a certified prefix through the index where all the tail bounds start. There is a concrete mismatch at $n=4097$. The term $r=3$ in [the proper-power budget](../LegendreConjecture/Frontier/SquarePsi.lean) alone gives $\log(n^2+2n)/(3n)>0.00135$, larger than $1/4000$. This is an upper bound on possible contamination. It says nothing about whether that interval actually contains a cube. A larger prefix or a sharper finite estimate is necessary to use this version of the criterion.

[EffectiveCutoff.lean](../LegendreConjecture/EffectiveCutoff.lean) gives a different test starting at $n=4097$. Use the fixed smooth bump $\eta$ in that file, $T=n+2$ and a finite zero cutoff $H\ge\max(10,4\pi T)$. Write $A_{n,H}$ for `truncatedCutoffAverage`, $P_n$ for `cutoffPole`, $C_\eta$ for `compactMomentBound` and $B_n$ for `properPowerBound`. Under RH it suffices that for every $n>4096$ there exists such an $H$ with
$$
2 A_{n,H}+\frac{4\pi}{n^2}+\frac{79872 C_\eta}{T\sqrt H}+B_n<P_n .
$$
The cutoff formula in the file makes the term involving $H^{-1/2}$ at most any prescribed $\varepsilon>0$. The theorem uses the verified prefix directly. The displayed strict inequality is an open premise, and no numerical bound on the bump moment is assumed.

## Numerical check of the open condition

[The scan](../scripts/check_one_sided_zeros.py) uses the first 100,001 entries of [Odlyzko's zeros6 table](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/index.html) from the [SageMath archive](https://mirrors.mit.edu/sage/spkg/upstream/database_odlyzko_zeta/database_odlyzko_zeta-20061209.tar.bz2). It checks the [SageMath SHA-256](https://github.com/sagemath/sage/blob/develop/build/pkgs/database_odlyzko_zeta/checksums.ini) before reading the table. Run with Python 3.11 or later and NumPy using `python3 scripts/check_one_sided_zeros.py /path/to/database_odlyzko_zeta-20061209.tar.bz2`.

Between jumps a positive $C_n(V)/V$ decreases, so it suffices to test the lower endpoint and each jump. For $4097\le n\le11922$ the largest observed ratio was $0.04545167$ at $n=5516$, $V=3259.539730686$. This is a floating-point diagnostic with tabulated ordinates. It certifies neither a prime nor an analytic estimate.
