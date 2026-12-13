# Empty square intervals and long ranges of zero heights

Let $x=n^2+n+1/2$, $T=n+2$ and $C(V)=\sum_{0<\gamma\le V}\cos(\gamma\log x)$, counting positive zeta ordinates with multiplicity. Assume RH and the abc inequality with exponent $9/8$. Below, all implied constants may depend on the fixed bump and the abc constant.

**Claim.** If $(n^2,(n+1)^2)$ contains no prime, then for every $a\ge1/2$ and $L\ge1$,
$$
 \frac1L\int_a^{a+L}\left|1-\frac{2C(tT)}T\right|^2dt
 \ll \frac1{\min(L,\sqrt n)}
   + \frac{\log^4(2n)}{n^{2/9}}
   + \frac{\log^2(2+(a+L)T)}{T^2}. \tag{1}
$$
Thus on any sequence of empty intervals with $n\to\infty$, the normalized sum $C(tT)/T$ must tend to $1/2$ in relative measure on **every** such sequence of windows with $L\to\infty$ and $\log(2+(a+L)T)=o(T)$. This is a necessary condition on empty intervals. A single sequence of windows, one per sufficiently large $n$, on which a fixed positive proportion of heights satisfies $C(tT)/T\le1/2-\delta$ for fixed $\delta>0$ suffices for eventual Legendre. Whether these windows always exist remains open.

## Why a nearby prime power matters

Let $m=p^r$ be an interior proper prime power. No square occurs, so $r\ge3$. Write $A=(2n+1)^2,\ B=4m,\ d=|A-B|$ and $g=\gcd(A,B)$. Apply the [abc inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ClassicalABC.lean#L53-L58) to the coprime triple formed from $\min(A,B)/g$, $d/g$ and $\max(A,B)/g$. In the notation of [PronicPowerDistance.lean](../LegendreConjecture/PronicPowerDistance.lean), $c^8\le K\operatorname{rad}(abc)^9$. All primes in the first and last terms divide $2(2n+1)p$, so
$$
 (2n+1)^{16}\le\max(A,B)^8
 \le K(2(2n+1)p)^9d^9/g \le K2^9(2n+1)^{15}d^9 .
$$
Here $p^9\le (n+1)^6$. Since $d\le3|2m-2n(n+1)-1|$, we obtain
$$
 2n+1\le K\,6^9 |2m-2x|^9.
$$
This avoids any assumption that $p$ is coprime to $2n+1$. For the terms with $|u_m|\le1$ in the [local explicit formula](09-one-sided-zeros.md#1-a-local-explicit-formula-for-sharp-cutoffs), $u_m=T\log(m/x)$, the factors $\sqrt m\,|u_m|$ are at least a constant times $n^{1/9}$ whenever the von Mangoldt weight is nonzero and the interval is empty. There are $O(\log n)$ proper powers, one at most per exponent. The resulting sine sum is $O(n^{-1/9}\log^2 n)$ **uniformly in $t$**, even where the elementary bound for sinc would grow with $t$. [PronicSignal.lean](../LegendreConjecture/PronicSignal.lean) checks the finite bound with an integer distance parameter.

## Exterior energy

Write $b_m=\eta(\log(m/x))\Lambda(m)/\sqrt m$ with the smooth bump from the local formula. Uniformly for $t\ge1/2$ that formula gives
$$
 1-2C(tT)/T=\sum_m b_m\frac{\sin(tu_m)}{\pi u_m}
    + O(\log(2+tT)/T).
$$
The convolution error at the two cutoff heights uses the unit-strip zero count there. The pole error is $O(1/T)$ by $\sqrt{x}/T=1+O(1/T)$ and rapid Fourier decay. Unlike the fixed-window proof, the zero sum here runs all the way to $(a+L)T$.

Restrict to $S=\{m:|u_m|>1,\ b_m\ne0\}$. Write $R=\min(L,\sqrt n)$. A frequency interval of length $1/R$ meeting the support corresponds to an integer interval of length comparable to $n/R$, which is at least a constant times $\sqrt n$. The [Brun–Titchmarsh inequality](https://arxiv.org/pdf/2107.14468#page=7) gives total $b_m$ mass $O(1/R)$ there. The proper powers cost at most $O(\log^2 n/n)$ on such an interval. Summing unit bins therefore gives $\sum_{m\in S} b_m/u_m^2=O(1)$.

Let $W(t)=2(1-|t-a-L/2|/L)_+$. It majorizes one on the desired window. Its cosine transform at $v$ has absolute value at most $2L$, and at most $8/(Lv^2)$ for $v\ne0$. For each $i\in S$, partition by the distances $|u_i-u_j|\in[k/R,(k+1)/R)$. After division by $L$, the first bin contributes $O(1/R)$ and the others in total contribute $O(R/L^2)$, since $\sum_{k\ge1}k^{-2}$ converges. Thus
$$
 \sup_{i\in S}\sum_{j\in S} b_j
 \left|\int W(t)\cos(t(u_i-u_j))\,dt\right| \ll L/R.
$$
Bound the squared sine sum by the squared modulus of the complex exponential sum with coefficients $b_i/u_i$. Pair the terms using $2/|u_i u_j|\le1/u_i^2+1/u_j^2$. This proves the exterior contribution to (1). Combining the three errors proves (1).

[WindowEnergy.lean](../LegendreConjecture/WindowEnergy.lean) proves the tent bounds and the finite energy argument. [MovingWindowCriterion.lean](../LegendreConjecture/MovingWindowCriterion.lean) uses the one-sided version, with the squared positive part of $1-2C/T$. It requires the explicit formula inequality, the row bound, and the abc input. It proves an effective implication from a verified prefix and a witness window exceeding the derived bound for every later index. The asymptotic estimates in this note and the missing existence of the witnesses are outside that formal theorem.
