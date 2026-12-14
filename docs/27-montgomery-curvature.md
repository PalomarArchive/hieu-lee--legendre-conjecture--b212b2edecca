# Three Montgomery samples at a square center

For $n\in\mathbb N$, put $T=n+2$, $H=2\pi T$, $V=n^2+n+1/2$ and $y_n=\log V$. Use the [signed cutoff average](18-dyadic-cancellation.md)
$$
Q_n=\frac{1}{T}\sum_{0<\gamma\le H}W_T(\gamma)\cos(\gamma y_n),
\qquad W_T(x)=\frac{2\pi-x/T+\sin(x/T)}{2\pi}.
$$
Each positive ordinate of a nontrivial zeta zero occurs with its analytic multiplicity. At this same height in all three samples, define
$$
\begin{aligned}
S_H(y)&=\sum_{0<\gamma\le H}e^{i\gamma y},\\
F_H(y)&=\sum_{0<\gamma,\gamma'\le H}
       \frac{4\cos((\gamma-\gamma')y)}{4+(\gamma-\gamma')^2},\\
D_H(y,a)&=2\cosh(2a)F_H(y)-F_H(y+a)-F_H(y-a),\\
\mathcal D_n(a)&=\frac{D_H(y_n,a)}{4aT} \qquad (a>0).
\end{aligned}
$$
The sum for $F_H$ includes all ordered pairs and the diagonal. This is Montgomery's ordinary pair sum before normalization. [Montgomery, §1](https://public.websites.umich.edu/~hlm/paircor1.pdf)

## The finite estimate

For every $n$, every real $a>0$ and every integer $L\ge2$, Lean proves
$$
|Q_n|\le
\sqrt{\left(C+\frac{L+1}{aT}\right)\mathcal D_n(a)}
+\left(\frac{2L}{aT}+\frac{16}{L}\right)\frac{M_H}{T},
\qquad C=\frac13+\frac{5}{8\pi^2},
$$
where $M_H$ counts the positive ordinates through $H$ with multiplicity. The finite estimate is independent of RH. [CurvatureBound.lean](../LegendreConjecture/CurvatureBound.lean)

The transform of $e^{-2|t|}$ is $4/(4+u^2)$ at angular frequency $u$, so $F_H(y)=\int_{\mathbb R}e^{-2|t|}|S_H(y+t)|^2\,dt$. In the three-term combination the translated weights cancel outside $[-a,a]$, giving
$$
D_H(y,a)=2\int_{-a}^{a}\sinh(2(a-|t|))|S_H(y+t)|^2\,dt\ge0.
\tag{1}
$$
The lower bound $\sinh v\ge v$ for $v\ge0$ gives a triangular weight. Its transform gives the kernel $K(x)=(\sin(\pi x)/(\pi x))^2$, with $K(0)=1$. For distinct ordinates $\gamma_j$ of masses $m_j$, set $x_j=a\gamma_j/(2\pi)$ and $c_j=m_j\cos(\gamma_j y_n)$. The triangular integral bounds $4a^2\sum_{i,j}c_ic_jK(x_i-x_j)$ from above, since the sine coefficients contribute another nonnegative quadratic form. [MontgomeryBend.lean](../LegendreConjecture/MontgomeryBend.lean)

The integer sites give orthonormal tests in the kernel Gram space since $K(j-k)=\mathbf1_{j=k}$ for integers $j,k$. With $b=aT$, sample the clamped cutoff $g(x)=W_T((2\pi/a)\max(0,\min(b,x)))$ at the integers from $-L$ through $\lfloor b\rfloor$. Bessel's inequality bounds the squared interpolated sum by the kernel energy times $\sum_k g(k)^2\le Cb+L+1$. Here $C=\int_0^1(1-v+\sin(2\pi v)/(2\pi))^2\,dv$. The partition $\sum_{k\in\mathbb Z}K(x-k)=1$, the Lipschitz bound for $g$, and the inverse-square kernel tail bound the interpolation error by $2L/b+16/L$ per ordinate. Dividing by $T$ gives the finite estimate. [CurvatureKernel.lean](../LegendreConjecture/CurvatureKernel.lean) · [CurvatureGram.lean](../LegendreConjecture/CurvatureGram.lean) · [CurvatureGrid.lean](../LegendreConjecture/CurvatureGrid.lean) · [CurvatureApprox.lean](../LegendreConjecture/CurvatureApprox.lean)

## Uniform transfer and the open estimate

Call $a$ admissible if $a\ge a_0(n)=(\log T)^4/T$. For every $\varepsilon>0$ there exists $N_\varepsilon$ such that for every $n\ge N_\varepsilon$ and every admissible $a$,
$$
|Q_n|\le\sqrt{(C+\varepsilon)\mathcal D_n(a)}+\varepsilon.
$$
Take $L=\lceil(\log T)^2\rceil$ and use the unconditional zero count $M_H=O(T\log T)$. The starting index is independent of $a$. [CurvatureLimit.lean](../LegendreConjecture/CurvatureLimit.lean) · [ZeroBands.lean](../LegendreConjecture/ZeroBands.lean)

The threshold in [CurvatureTransfer.lean](../LegendreConjecture/CurvatureTransfer.lean) is
$$
c_* = \frac{1}{4C}=\frac{6\pi^2}{8\pi^2+15}=0.630264\ldots .
$$
For every fixed $0\le c<c_*$ there are $\delta>0$ and $N$ such that for every $n\ge N$ and every admissible $a$, $\mathcal D_n(a)\le c$ implies $|Q_n|\le1/2-\delta$. Indeed, $\sqrt{Cc}<1/2$, and $\varepsilon$ can be chosen to preserve a fixed gap. Under RH the explicit-formula prime-mass bound implies that for every fixed $c<c_*$, every sufficiently large empty square interval has $\mathcal D_n(a)>c$ at every admissible width. [SquareExplicitFormula.lean](../LegendreConjecture/SquareExplicitFormula.lean)

**The open input for the actual zeta zeros** is a fixed $c<c_*$, for example $c=0.62$, and an $N$ such that for every $n\ge N$ with $Q_n\ge1/4$ some admissible $a$ satisfies $\mathcal D_n(a)\le c$. At indices with $Q_n<1/4$ there is already a saving below $1/2$. The two cases give a uniform saving for all sufficiently large indices, so the RH transfer gives a prime strictly between $n^2$ and $(n+1)^2$ for every sufficiently large $n$. The [Lean 4.34.1 specializations](../scripts/upstreams/checked/CurvatureAverages.lean) supply RH from the checked replay and retain the one-sided estimate as a premise. A proof for every positive index would also need an effective starting index covered by a verified prefix.

## The smallest admissible width minimizes the normalized bend

For fixed $n$, (1) expresses $\mathcal D_n(a)$ as the integral of $|S_H(y_n+t)|^2/(2T)$ against the weight $\sinh(2(a-|t|))/a$ on $|t|\le a$, extended by zero. For $r=|t|$ and $a>r$, the derivative of the weight has the sign of
$$
2a\cosh z-\sinh z=2r\cosh z+(z\cosh z-\sinh z),\qquad z=2(a-r).
$$
Both terms are nonnegative since $z\cosh z-\sinh z$ vanishes at zero and has derivative $z\sinh z\ge0$. The weight joins continuously to zero at $a=r>0$. Pointwise comparison of the weights proves that $\mathcal D_n(a)$ is nondecreasing for all $a>0$.

[CurvatureMonotone.lean](../LegendreConjecture/CurvatureMonotone.lean) establishes that the open input is equivalent to requiring $\mathcal D_n(a_0(n))\le c$ at every sufficiently large index with $Q_n\ge1/4$. Thus at each such index only the three ordinary samples $F_H(y_n)$ and $F_H(y_n\pm a_0(n))$ enter the bend, all at one height $H$ and one predetermined width. The width minimizes the normalized bend over the admissible range of this transfer.

## Precision of the three samples

In Montgomery's convention the normalized function is $F_H(\alpha\log H)/(T\log H)$. Here all three $\alpha$ values tend to $2$. The strong pair-correlation conjecture predicts $F_H(y_n+s)=T\log H+o(T\log H)$ for $s=0,\pm a_0$, by uniformity on bounded intervals above $1$. [Montgomery, §1, equation (11)](https://public.websites.umich.edu/~hlm/paircor1.pdf)

The common main term contributes $(\cosh(2a_0)-1)\log H/(2a_0)=O(a_0\log H)=o(1)$ to $\mathcal D_n(a_0)$. An undifferenced $o(T\log H)$ error gives too little precision to bound the signed combination of the three residuals from above on the scale $a_0T$. Individual errors $o(a_0T)$ would suffice. The open input allows cancellation between errors because it only bounds the signed combination. This precision requirement concerns this inversion and its uniform pointwise conclusion.

One can also estimate at the larger admissible width $a=1/(4\log T)$, where the leading term contributes $1/4+o(1)$ and uniform individual errors $o(T/\log T)$ suffice. A two-term pair-correlation asymptotic with the $O(H/\log^8 H)$ remainder assumed by Chan over a range containing these samples would suffice at this width. [Chan, Theorem 4.1](https://arxiv.org/pdf/math/0206292)
