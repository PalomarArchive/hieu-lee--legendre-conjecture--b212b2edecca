# When can the zero sum stay aligned?

Write $x=n^2+n+1/2$, $T=n+2$ and
$$
 C_n(V)=\sum_{0<\gamma\le V}\cos(\gamma\log x),\qquad
 F_n(t)=1-\frac{2C_n(tT)}{T}.
$$
Count positive zeta ordinates with multiplicity. Persistent alignment means that $F_n$ stays close to zero on every long window in the sense specified below.

**Results assuming RH.** A shift of the cutoff by $2\pi x$ almost reverses the sign of $F_n$ in mean square. For most $n$ we can exhibit two windows with opposite signs at heights $O(n^2)$. For arbitrary sequences of $n$ we characterize persistence exactly by the disappearance of a weighted mass of prime powers near $x$. Adding abc lets us count only primes. This last characterization explains the obstacle to proving Legendre by excluding persistence at every large $n$.

**Scope of the Lean proofs.** The finite phase, window and resonance inequalities below are unconditional. [AlignmentOrbits.lean](../LegendreConjecture/AlignmentOrbits.lean) and [AlignmentLimit.lean](../LegendreConjecture/AlignmentLimit.lean) transfer the phase estimates to the actual zero sums under RH. Take $n\to\infty$, $a\ge1/2$, $1\le R\le\min(L,\sqrt n)$ and integers $1\le k\le R^2$. For $\sqrt{k}/R\to0$ it suffices that $\log((a+L)T+10)/T\to0$. The same limit then holds at the translated right endpoint $b=a+L+k\cdot 2\pi x/T$, since $k\le n$. The proof uses the [uniform moving-window residual bound](../LegendreConjecture/MovingEnergyControl.lean). The signed maximum and the inverse theorem for persistent alignment below are paper arguments. No lower bound for the central prime mass at every anchor is proved here.

## 1. Two estimates for a finite sum

Use the [local explicit formula](09-one-sided-zeros.md#1-a-local-explicit-formula-for-sharp-cutoffs) with a fixed even smooth bump $\eta$ equal to one near zero, supported in $(-1,1)$ and taking values in $[0,1]$. Put
$$
 u_m=T\log(m/x),\qquad b_m=\eta(u_m/T)\frac{\Lambda(m)}{\sqrt m},\qquad
 S(t)=\sum_{m\ge2} b_m\frac{\sin(tu_m)}{\pi u_m}.
$$
The half-integer center ensures $u_m\ne0$. Under RH the [moving-window estimate](11-moving-zero-windows.md#exterior-energy) gives
$$
 F_n(t)=S(t)+O\left(\frac{\log(2+tT)}{T}\right)\qquad(t\ge1/2). \tag{1}
$$
No hypothesis on prime powers is needed for (1).

Write $\langle f\rangle_J$ for the average on $J=[a,a+L]$, $\|f\|_J^2=\langle |f|^2\rangle_J$ and $R=\min(L,\sqrt n)$, with $L\ge1$. Each frequency interval of length $1/R$ has $b$-mass $O(1/R)$. Indeed, on the support the corresponding length in $m$ is comparable to $n/R\ge\sqrt n$. Apply [Brun–Titchmarsh](https://arxiv.org/pdf/2107.14468#page=7) and charge $O(\log^2 n/n)$ for the proper powers. For each exponent at least two the spacing is $\gg n$ there.

For $r\ge1/R$, dyadic summation gives $\sum_{|u_m|>r} b_m/u_m^2\ll1/r$. For arbitrary complex coefficients $c_m$ we also have
$$
 \left\|\sum_m b_m c_m e^{itu_m}\right\|_J^2
 \ll \frac1R\sum_m b_m |c_m|^2. \tag{2}
$$
Majorize the window by the tent $2(1-|t-a-L/2|/L)_+$. Its Fourier transform divided by $L$ has modulus bounded by $\min(2,8/(L^2v^2))$, by translating the tent to the origin and integrating. For each $u_i$ the sum of this bound at $v=u_i-u_j$ with weights $b_j$ is $O(1/R+R/L^2)$ by bins of length $1/R$. Expand the square and use $2|c_i c_j|\le |c_i|^2+|c_j|^2$. See [WindowEnergy.lean](../LegendreConjecture/WindowEnergy.lean) for the real sine version.

In particular the restriction $S_{>r}$ to $|u_m|>r$ satisfies
$$
 \|S_{>r}\|_J^2\ll \frac1{Rr},\qquad
 |\langle S_{>r}\rangle_J|\ll\frac1{Lr}. \tag{3}
$$
The second bound follows by integrating each sine. These estimates hold for any subset of the indicated frequencies.

## 2. Alternating windows at polynomial height

Set $P=2\pi x/T$. For integers $1\le k\le R^2$ and $a\ge1/2$,
$$
 \begin{aligned}
 \|F_n(\cdot+kP)-(-1)^k F_n\|_J^2
 &\ll \frac{\sqrt k}{R}+
 \frac{\log^2(2+(a+L+kP)T)}{T^2},\\
 |\langle F_n(\cdot+kP)-(-1)^k F_n\rangle_J|
 &\ll \frac{\sqrt k}{L}+\frac{\log(2+(a+L+kP)T)}{T}.
 \end{aligned} \tag{4}
$$
Both bounds hold uniformly in the anchor. The shift in the actual zero cutoff $V$ is $2\pi kx$.

Indeed $e^{2\pi i k(m-x)}=(-1)^k$. For $z=\log(m/x)$ on the support, $|e^z-1-z|\le z^2$ and $x\le T^2$. Thus
$$
 |e^{ikPu_m}-(-1)^k|\le\min(2,2\pi k u_m^2).
$$
Apply (2) with $c_m=(e^{ikPu_m}-(-1)^k)/(\pi u_m)$. Below $|u_m|\le k^{-1/2}$ the squared coefficients are $O(k)$ and the mass is $O(k^{-1/2})$. Above this threshold use the dyadic bound before (2). This proves the first inequality via (1). For the second, the integrated endpoint differences for $S$ cost at most
$$
 \frac1L\sum_m b_m\min\left(4k,\frac4{\pi u_m^2}\right)\ll\frac{\sqrt k}{L}.
$$
Lean checks the [phase bounds](../LegendreConjecture/HalfIntegerPhase.lean) and the [finite integrated bound](../LegendreConjecture/HalfIntegerWindow.lean).

**Consequence.** Fix $0<\varepsilon<1$. For $N\le n<2N$, $L=L(N)\to\infty$, $L\le\sqrt N$, and $J=[1/2,1/2+L]$, all but
$$
 O_\varepsilon(L^2\log^2 N)
$$
anchors satisfy $\|F_n-1\|_J\le\varepsilon$. For these same anchors, simultaneously for $1\le k\le K=o(L^2)$, we have $\|F_n(\cdot+kP)-(-1)^k\|_J\le\varepsilon+o(1)$ by (4). In particular $C_n/T$ is near zero on the first window and near one on the next, with mean-square errors as small as desired for most anchors if $L=o(\sqrt N/\log N)$. There is no abc assumption.

**Proof.** Fix a large constant $A$ and restrict to $|u_m|\le A/L$. The discarded part has norm $O(A^{-1/2})$ by (3). Put $v=L u_m$. On $[-A,A]$ the measure $\sum_m Lb_m\,\delta_{Lu_m}$ approximates ordinary length on any fixed finite partition, to any fixed relative accuracy, outside $O_{A,\text{partition},\text{accuracy}}(L^2\log^2 N)$ anchors.

To verify this, a bin $(v_1,v_2]$ corresponds to $(x e^{v_1/(LT)},x e^{v_2/(LT)}]$ of length $h_n\sim(v_2-v_1)n/L$. There $Lb_m=(1+o(1))L\Lambda(m)/n$. Use the RH [Selberg integral bound, Lemma 6, (6.4)](https://arxiv.org/pdf/1601.06902#page=6)
$$
 \int_0^X |\psi(y+h)-\psi(y)-h|^2dy\ll Xh\log^2(2X/h)
$$
with $X=6N^2$. For relative tolerance $\rho\in(0,1/2)$ split the anchors into a bounded number of blocks with $h_0\le h_n\le(1+\rho/10)h_0$ on each. In a deficient bin slide a length $(1-\rho/4)h_0$ inside it. In an excessive bin slide a length $(1+\rho/2)h_0$ containing it. In either case there are $\gg_\rho h_0$ starting points with discrepancy $\gg_\rho h_0$. These sets are disjoint for different $n$ at the same bin and block, since the centers are separated by at least $2N$ and $h_0=o(N)$. Each bad anchor costs $\gg_\rho h_0^3$ in the integral. This proves the count. A possible atom at the leftmost endpoint costs $O(L\log N/N)$.

The family $\sin(sv)/(\pi v)$, extended at zero, is uniformly continuous and bounded for $0\le s\le2$, $|v|\le A$. Choose the mesh and tolerance small enough after fixing $A$. With $s=t/L$, the inner sum is then uniformly close to $\int_{-A}^A\sin(sv)/(\pi v)\,dv$. This is $1+O(\min(1,1/(As)))$ for $s>0$ by the Dirichlet integral and integration by parts. Its error has norm $O(A^{-1/2})$ on $J$. Choose $A$ sufficiently large in terms of $\varepsilon$ and apply (1).

**Numerical check.** [check_phase_reversal.py](../scripts/check_phase_reversal.py) uses the same [pinned zero table](../scripts/check_one_sided_zeros.py) as the earlier test. For $32\le n\le107$, $L=\sqrt n$ and $k=1,2,3$ whenever both windows fit, the predicted sign gave smaller RMS error than the opposite sign in all 152 comparisons. The calculation splits at every jump of either step function. These are floating-point observations on a finite table.

## 3. How large can a signed window mean be?

The OpenAI [odd zeta values manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex#L260-L281) propagates polynomial equations at a comparison point to an entire group orbit. Its objects include $\zeta(3),\zeta(5),\ldots$. It gives no quantitative separation of the ordinates $\gamma$. Here we exploit the quantifier **every window** to test a whole orbit of prime-power phases. The averaging argument uses the [resonance method](https://arxiv.org/abs/0708.3990).

For $0<r\le1$ define
$$
 H_n(r)=\sum_{0<|u_m|\le r}\frac{\Lambda(m)}{\pi\sqrt m\,|u_m|}.
$$
Only prime powers in the open square interval contribute. The weight is asymptotic to $\Lambda(m)/(\pi|m-x|)$ uniformly in this range. For $2\le L\le\sqrt n$ put
$$
 \begin{aligned}
 g(L)&=\frac{\log(2L)}{\sqrt L},\qquad Y=\exp(A_0 n g(L)),\\
 W_n(L)&=\sum_{0<|u_m|\le 1/\sqrt L}
 \frac{\Lambda(m)}{\pi\sqrt m\,|u_m|}
 \left|\operatorname{sinc}(Lu_m/2)\right|,\qquad
 \operatorname{sinc}(v)=\frac{\sin v}{v}.
 \end{aligned}
$$
Let $e_n$ be the contribution to $H_n(1)$ from powers of two. Then $e_n=o(1)$ as shown below.

**Signed maximum.** Assume RH and choose a sufficiently large absolute $A_0$. For either $\sigma\in\{-1,1\}$ and every $a_0\ge1/2$ we have
$$
 \sup_{a_0\le a\le a_0+Y}
 \sigma\langle F_n\rangle_{[a,a+L]}
 = W_n(L)+O\left(g(L)+e_n+\frac{\log(2+(a_0+L)T)}T\right). \tag{5}
$$
In particular the two extrema are attained to vanishing absolute error within a range with $\log Y=o(n)$ when $L\to\infty$ and $\log(2+a_0)=o(n)$.

**The factor 2.** At most one power $m=2^j$ occurs in $H_n(1)$ for large $n$. If $|m-x|$ stayed bounded infinitely often, then $(2n+1)^2-2^{j+2}=d$ for some fixed odd $d$ infinitely often. Pass to $j+2=3l+s$ with fixed $s\in\{0,1,2\}$. Then
$$
 (2^s(2n+1))^2=(2^{l+s})^3+2^{2s}d,
$$
contradicting [Mordell's finiteness theorem](https://kconrad.math.uconn.edu/ross2008/mordell.pdf#page=19) for a fixed nonzero constant. Hence the weight $\ll\log 2/|m-x|$ tends to zero whenever such a power occurs. This argument supplies no uniform rate here.

**Reduction to a finite orbit.** The frequencies $|u_m|>1/\sqrt L$ cost $O(1/\sqrt L)$ in the mean by (3). Drop powers of two for an additional error at most $e_n$. Write the remaining $m$ as $p^{r_p}$. Each odd prime base occurs at most once because the ratio of the endpoints is less than two for large $n$. Write $v_p=|u_m|$, let $d_p$ be the corresponding nonnegative summand of $W_n(L)$, and put $t=a+L/2$. Averaging the sine gives
$$
 \frac{\sigma b_m}{\pi u_m}\operatorname{sinc}(Lu_m/2)\sin(tu_m)
 =d_p\cos(tu_m-\theta_p)
$$
for a choice $\theta_p=\pm\pi/2$. This gives the upper bound immediately, since $\log Y/T\le A_0g(L)$ in the error from (1).

For the lower bound choose integers
$$
 M_p=\left\lceil\min(v_p^{-1/2},L^{-1/2}v_p^{-1})\right\rceil,\quad
 K=\sum_p M_p,\quad
 \mathcal B=\prod_p\{0,\ldots,M_p\},\quad J_0=|\mathcal B|\le2^K .
$$
We need the two estimates
$$
 K\ll \frac{n g(L)}{\log n},\qquad
 \sum_p\frac{d_p}{M_p+1}\ll g(L). \tag{6}
$$
For a dyadic shell $v/2<v_p\le v$, $n^{-1/2}\le v\le L^{-1/2}$, the number of terms is $O(nv/\log n)$ by Brun–Titchmarsh, including $O(\log n)$ proper powers. Its $b$-mass is $O(v)$. Below $1/L$ the costs in (6) are $O(n\sqrt v/\log n)$ and $O(\sqrt v)$. Above $1/L$ use $|\operatorname{sinc}(Lu_m/2)|\le2/(Lv_p)$ to get $O(n/(\sqrt L\log n))$ and $O(1/\sqrt L)$ per shell. Split the shells at $1/L$. For $v_p<n^{-1/2}$, use $v_p\asymp |m-x|/n$ and sum over all half-integer distances up to $O(\sqrt n)$. The two costs are $O(n^{3/4})$ and $O(n^{-1/4}\log n)$ respectively. Both are absorbed since $g(L)\gg n^{-1/4}\log n$ throughout the stated range. The same spacing gives $\sum d_p\ll\log^2 n$.

Write $D=2x$, $B=2(n+1)^2$, and $w_e=\sum_p e_p u_{p^{r_p}}$. For distinct nonnegative exponent vectors of total degree at most $K+1$,
$$
 |w_e-w_f|\ge\Delta=T B^{-2(K+1)}.
$$
Exponentiating the difference divided by $T$ gives a ratio of two positive integers bounded by $B^{2(K+1)}$. Equality would force equal total degrees by taking valuations at 2, since $D$ and the bases are odd. The denominators would then cancel, and the valuations at the distinct bases force equality coordinate by coordinate. This proof also covers bases dividing $D$. Apply the integer gap and the mean value theorem to the logarithm. Lean checks [separation](../LegendreConjecture/PrimeFrequencySeparation.lean) and [the shifted gaps](../LegendreConjecture/PrimeBoxGaps.lean).

On the interval of possible $t$ of length $Y$ average against
$$
 Q(t)=J_0^{-1}\left|\sum_{e\in\mathcal B}
 \exp\left(iw_e t-i\sum_p e_p\theta_p\right)\right|^2.
$$
Every nonconstant exponential in $Q$ or $Qe^{itu_m}$ has mean of modulus at most $2/(Y\Delta)$. The constant terms give
$$
 \langle Q\rangle=1+O(E),\qquad
 \langle Qe^{itu_m}\rangle=\frac{M_p}{M_p+1}e^{i\theta_p}+O(E),
 \qquad E=\frac{2J_0}{Y\Delta}.
$$
Indeed the shifted diagonal consists exactly of pairs $f=e+\mathbf 1_p$, which exclude the upper face $e_p=M_p$. By (6) we can choose $A_0$ so that $E\le\exp(-c n g(L))$ with fixed $c>0$. Divide the weighted average by $\langle Q\rangle$. Nonnegativity of $Q$ gives a point where the cosine sum is at least
$$
 \sum_p d_p-\sum_p\frac{d_p}{M_p+1}-O(E\log^2 n).
$$
This proves (5), including the empty sum case. Lean verifies the [integral estimate](../LegendreConjecture/OrbitResonance.lean), the [diagonal count](../LegendreConjecture/ResonanceBox.lean), the [weighted comparison](../LegendreConjecture/BoxCosine.lean) and the [combined finite theorem](../LegendreConjecture/PrimeResonance.lean). The latter asserts existence above any nonnegative threshold satisfying the displayed finite comparison in the code. The unrestricted signed-average argument above also covers a negative lower bound.

## 4. An inverse theorem for persistent alignment

Fix any infinite set $\mathcal N$ of anchors and take limits along it. A sequence of windows $J_n=[a_n,a_n+L_n]$ is admissible when $a_n\ge1/2$, $L_n\to\infty$ and $\log(2+(a_n+L_n)T)=o(T)$. Under RH the following are equivalent.

1. $\|F_n\|_{J_n}\to0$ for every admissible sequence.
2. For every admissible sequence and every fixed $\varepsilon>0$, the relative measure of $\{t\in J_n:F_n(t)>\varepsilon\}$ tends to zero.
3. $H_n(r_n)\to0$ for every positive $r_n\to0$.

The same equivalence holds with $-F_n$ in item 2. In particular one-sided persistence forces two-sided mean-square persistence.

From 3, split at $r=1/\sqrt R$ in (1). The inner part is bounded by $H_n(r)$ and the outer part tends to zero in norm by (3). Thus 1 holds, and 2 follows from Chebyshev's inequality.

If 3 fails, pass to a subsequence with $H_n(r_n)\ge\eta_0>0$. Replace $r_n$ by $\max(r_n,n^{-1/2})$ and take $L=1/r_n$. With $H=H_n(1/L)$,
$$
 W_n(L)\ge \operatorname{sinc}(1/2)\,H.
$$
By (5) starting at $a_0=1/2$, for either sign there is an admissible window with $\langle\sigma F_n\rangle_J\ge H/2$ for large $n$. The mean is continuous in the starting point. By (3) with $r=1/L$ we have $\|F_n\|_J\le H+C$ for an absolute $C$. Cauchy–Schwarz now gives
$$
 \frac{|\{t\in J:\sigma F_n(t)>H/4\}|}{L}
 \ge \left(\frac{H}{4(H+C)}\right)^2.
$$
This is bounded away from zero. Complete the sequence off the subsequence using $a=1/2$, $L=\log n$ for large $n$. This contradicts 2.

In fact the exact size of the worst alignment failure is
$$
 \sup_{(J_n)\ \mathrm{admissible}}\limsup_{n\in\mathcal N}\langle\sigma F_n\rangle_{J_n}
 =\sup_{(J_n)\ \mathrm{admissible}}\limsup_{n\in\mathcal N}\|F_n\|_{J_n}
 =\lim_{r\downarrow0}\limsup_{n\in\mathcal N}H_n(r). \tag{7}
$$
For the upper bound split at fixed $r$ in (3), then send $r$ to zero. For the lower bound choose $r_j\downarrow0$ and increasing $n_j\in\mathcal N$ with $H_{n_j}(r_j)$ tending to the right side, allowing infinity. Take $L=\min(r_j^{-1/2},\sqrt{n_j})$. Then $Lr_j\to0$ so $W_{n_j}(L)\ge(1-o(1))H_{n_j}(r_j)$. Apply (5) as before.

### How many exceptions can remain?

Any set $\mathcal N$ satisfying persistence has
$$
 |\mathcal N\cap[N,2N)|\ll_{\mathcal N}\log^2 N .
$$
Indeed 3 implies $\lim_{r\downarrow0}\limsup_{n\in\mathcal N} H_n(r)=0$ by a diagonal choice. Fix $r\in(0,1/2)$ small enough that $H_n(r)<1/(16\pi)$ eventually along this set. Put $h=rN/8$. The shell $(x+h,x+2h]$ lies in $|u_m|\le r$. If its $\psi$-mass were at least $h/2$ then $H_n(r)\ge(1-o(1))/(4\pi)$. Otherwise sliding an interval of length $3h/4$ inside the shell gives a deficit of at least $h/4$ over starts of length $h/4$. These ranges are disjoint across anchors. The Selberg integral used in Section 2 bounds the count by $O(N^2\log^2 N/h^2)$.

We can also force **growing** deviations. Fix $0<\alpha<1/2$ and $1/2<\beta<1-\alpha$. Take $L=N^\alpha$. Except for $O_{\alpha,\beta}(N^{2-2\beta}\log^2 N)$ anchors in $[N,2N)$, we have $H_n(1/L)\gg_{\alpha,\beta}\log N$. To see this apply the same shell argument at $h=2^jN^\beta$ for $j\ge0$ up to $h\le N^{1-\alpha}/8$. Sum the exceptional counts geometrically. Each of the remaining anchors has $\gg_{\alpha,\beta}\log N$ disjoint shells contributing a positive constant each. The argument proving that item 2 implies item 3 then produces separate windows with $F_n>c\log N$ and $F_n<-c\log N$ on a positive proportion of their lengths. The search range here is the larger one in (5).

### The remaining gap

With [abc at exponent $9/8$](11-moving-zero-windows.md#why-a-nearby-prime-power-matters), the total proper-power contribution to $H_n(1)$ is $O(n^{-1/9}\log^2 n)$. Apply the distance bound only to those terms, regardless of the primes in the interval. Thus (7) and the equivalence hold with $H_n$ replaced by its prime part $H_n^{\rm prime}$.

Consider the [uniform witness proposed in the earlier argument](11-moving-zero-windows.md). We want **one admissible sequence** and constants $\varepsilon,\rho>0$ such that for every sufficiently large $n$, at least a fraction $\rho$ of its window satisfies $F_n>\varepsilon$. Under RH and the stated abc bound this is equivalent to
$$
 \lim_{r\downarrow0}\liminf_{n\to\infty} H_n^{\rm prime}(r)>0. \tag{8}
$$
Indeed, such a witness gives $\|F_n\|_{J_n}\ge\varepsilon\sqrt\rho$. Splitting at any fixed $r>0$ using (3) gives $\liminf_n H_n^{\rm prime}(r)\ge\varepsilon\sqrt\rho$. Conversely if (8) holds, take $c>0$ smaller than its left side. For each $j\ge2$ choose increasing thresholds $N_j\ge j^2$ such that $H_n^{\rm prime}(1/j)\ge c$ for all $n\ge N_j$. Use $L=j$ on $[N_j,N_{j+1})$. The signed maximum and Cauchy–Schwarz argument give the required uniform witness.

Even the weaker goal of ruling out persistence on every infinite subsequence would imply that the nearest prime to $x$ has distance $o(n)$. Otherwise some fixed central fraction is prime-free infinitely often, and item 3 holds there. Legendre only asks for distance less than $n+1/2$. Thus a strategy that needs universal failure of persistence demands finer prime localization than the original question. The change of sign in (4) is compatible with an arbitrarily small starting signal. Neither the shift nor the freedom to choose the phases in (5) supplies the missing mass.
