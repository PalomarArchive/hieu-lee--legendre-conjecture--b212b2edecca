# A pair-correlation criterion at square centers

For an integer $n$ put $T=n+2$ and $V=n^2+n+1/2$. Use the [signed cutoff average](18-dyadic-cancellation.md)
$$
Q_n=\frac1T\sum_{0<\gamma\le2\pi T} W_T(\gamma)\cos(\gamma\log V),
\qquad
W_T(x)=\frac{2\pi-x/T+\sin(x/T)}{2\pi}.
$$
Each zero ordinate occurs with its analytic multiplicity. [FullCutoff.lean](../LegendreConjecture/FullCutoff.lean) proves this expression for the integral average. The existing energy estimate leaves only $O(\log^2 N)$ indices with $Q_n\ge1/4$ in $[N,2N)$. Even one such index could be a counterexample.

The [Montgomery curvature criterion](27-montgomery-curvature.md) gives a separate sufficient estimate using three ordinary pair-correlation values at the single height $2\pi T$.

## The open estimate

For each sufficiently large $n$ with $Q_n\ge1/4$, take the heights
$$
H_j=\pi T\,2^{-j},\qquad j\ge0,\qquad H_j\ge T/(\log T)^2.
$$
For a retained height $H$, set $M=8\pi\log H$. Write $\varphi_M$ for the convolution of the triangular function $\max(1-|t|/M,0)$ with the density $e^{-t^2}/\sqrt\pi$, divided by the value of the convolution at zero. Define
$$
P_H(n)=\sum_{H<\gamma,\gamma'\le2H}
 \cos((\gamma-\gamma')\log V)\,\varphi_M(\gamma'-\gamma).
$$
These are ordered pairs including the diagonal. Exchanging the two indices cancels the imaginary part of the corresponding exponential sum in [Gou, Wang and Xu, §5.2](https://arxiv.org/html/2611.18825v1#S5).

**Sufficient hypothesis.** At every such $n$, prove
$$
\sum_j \frac{P_{H_j}(n)}{\log H_j}\le 2T.\tag{1}
$$
The number of heights per index is $O(\log\log T)$. In particular, $P_H(n)\le H\log H/\pi$ for each retained block suffices since $\sum_j H_j\le2\pi T$.

[PairTransfer.lean](../LegendreConjecture/PairTransfer.lean) derives a pointwise upper bound for $Q_n$ strictly below $1/2$ from (1). Under RH this gives eventual Legendre by [the explicit formula](../LegendreConjecture/SquareExplicitFormula.lean). The [separate RH replay](../scripts/upstreams/checked/CriticalAverages.lean) supplies the RH premise. **The pair bound remains unproved.** The single-scale global second moment in the [deletion argument](22-extra-hypotheses.md) does not supply a bound at these individual centers.

## The real-variable proof

[PairWindow.lean](../LegendreConjecture/PairWindow.lean) uses the probability density
$$
K_M(x)=\frac1M\int_{-M/2}^{M/2}\sqrt{2/\pi}\,e^{-2(x-t)^2}\,dt .
$$
For $M\ge1$ it proves $0\le K_M\le 1/M$, $\int K_M=1$, $\int |x|K_M(x)\,dx\le2M$ and $0<d_M=\int K_M^2\le 1/M$. The [autocorrelation identity](../LegendreConjecture/PairWindowAutocorrelation.lean) follows by convolving the two uniform densities and the two Gaussian densities separately. It gives
$$
\int K_M(x-a)K_M(x-b)\,dx
=\frac{1}{M\sqrt\pi}\int_{\mathbb R}\max(1-|t|/M,0)e^{-((b-a)-t)^2}\,dt
=d_M\varphi_M(b-a).
$$

Let $A(x)$ and $B(x)$ be the sums over $H<\gamma\le2H$ of $K_M(x-\gamma)$ times $\cos(\gamma\log V)$ and $\sin(\gamma\log V)$ respectively. [PairCorrelation.lean](../LegendreConjecture/PairCorrelation.lean) defines the normalized correlation by $(\int (A^2+B^2))/d_M$ and expands it as the finite pair sum using the normalized overlap. This also proves nonnegativity.

On each block, take $g=W_T$ on $[H-H/10000,2H+H/10000]$ and zero elsewhere. [PairCutoff.lean](../LegendreConjecture/PairCutoff.lean) proves
$$
|g(x)-g(\gamma)|\le \frac{20004}{H}|x-\gamma|,
\qquad
\int g^2\le\int_H^{2H}W_T^2+\frac H{1000}.
$$
Only $\gamma$ is restricted to the original block. Inside the padded interval use the sine difference inequality. Outside it, $|x-\gamma|\ge H/10000$. The full weight satisfies
$$
\int_0^{2\pi T} W_T(x)^2\,dx
=T\left(\frac{2\pi}{3}+\frac{5}{4\pi}\right)\le \frac52 T.
$$

[PairEnergy.lean](../LegendreConjecture/PairEnergy.lean) uses $A g\le3(A^2+B^2)+g^2/12$, obtained by expanding $(6A-g)^2\ge0$. Replacing $g(x)$ with $g(\gamma)$ costs at most $2M(20004/H)$ per copy of a zero by the first-moment bound. Hence the signed contribution of one block to $TQ_n$ is at most
$$
\frac{3P_H(n)}{8\pi\log H}
+\frac1{12}\left(\int_H^{2H}W_T^2+\frac H{1000}\right)
+\frac{40008 M}{H}\sum_{H<\gamma\le2H}|\cos(\gamma\log V)|.
$$

[PairHeights.lean](../LegendreConjecture/PairHeights.lean) telescopes the blocks exactly. The last lower endpoint lies in $[T/\log^2 T,2T/\log^2 T)$. The [unit-interval zero count](../LegendreConjecture/ZeroBands.lean) bounds the omitted contribution by $O(T/\log T)$. On retained blocks $40008 M/H\le10^7\log^3(T)/T$ eventually. Multiplying by the total multiplicity $O(T\log T)$ gives $O(\log^4 T)$. Each error is eventually at most $T/1000$.

After division by $T$, (1) contributes at most $3/(4\pi)<0.239$. The integrated weight and padding together contribute at most $(2.5+0.008)/12=0.209$. Including the two remaining errors gives $Q_n<0.45$ eventually. At unselected indices $Q_n<1/4$ already. The argument yields an unspecified starting index, so a proof for every index still requires an effective threshold joined to a verified prefix.

## A sufficient bound for the logarithmic derivative

The following notation comes from Gou, Wang and Xu, [equations (2.9), (2.10), and (5.1)–(5.10)](https://arxiv.org/html/2611.18825v1). With $Z=\zeta'/\zeta$, $\sigma=1/\log H$, $d=1/2+\sigma$ and $z=2\sigma+ir$, define
$$
\begin{aligned}
P_1(z)&=Z'(1+z)-\sum_p\left(\frac{\log p}{p^{1+z}-1}\right)^2,\\
C_1(z)&=\zeta(1+z)\zeta(1-z)\prod_p
\left(1-\frac{(p^{-z}-1)^2}{(p-1)^2}\right),\\
W_H^*(z)&=\int_H^{2H}(t/(2\pi))^{-z}\,dt,\\
E_H(r)&=\int_H^{2H}Z(d+it)Z(d-it+ir)\,dt-H P_1(z)-W_H^*(z)C_1(z).
\end{aligned}
$$
[PairDerivative.lean](../LegendreConjecture/PairDerivative.lean) defines this differentiated error. The normalization uses the unscaled integral over $[H,2H]$. Lean checks absolute convergence of the prime sum and convergence of the Euler product for $\Re z\ge0$.

Let $f(r)=\varphi_M(r-2i\sigma)\cos((r-2i\sigma)\log V)$, using the entire extension of the Gaussian integral. The [real-axis identity](../LegendreConjecture/PairKernelIdentity.lean) identifies this complex kernel at real arguments with the normalized overlap used in the pair sum. The [kernel estimate](../LegendreConjecture/PairRatioKernel.lean) bounds $|f|$ by $58$ eventually on the retained scales. Intuitively, the Gaussian triangle contributes at most $1+o(1)$ and the cosine contributes at most $e^{4+o(1)}$ because $\log V/\log H=2+o(1)$.

[PairRatios.lean](../LegendreConjecture/PairRatios.lean) uses two explicit premises at each selected block.

1. The contour comparison
$$
P_H(n)\le\frac{H\log H}{6}+
\frac1{2\pi^2}\Re\int_{-2M}^{2M} f(r)E_H(r)\,dr.
$$
2. The averaged error estimate
$$
\int_{-2M}^{2M}|E_H(r)|\,dr\le\frac{H\log H}{20}.
$$

Their combination gives $P_H(n)\le (1/6+58/(40\pi^2))H\log H < H\log H/\pi$. To derive the first inequality, keep the signed error integral after applying (5.10). In Lemma 5.3 take $K_0=3$, $c=1/4$ and $\varepsilon=1/2$. The remaining error terms are $o(H\log H)$ since $V=H^{2+o(1)}$ and $M=8\pi\log H$. The residue has leading coefficient $1/(2\pi)<1/6$. [PairContour.lean](../LegendreConjecture/PairContour.lean) proves the comparison from the mixed-moment formula, analytic continuation after pole subtraction, decay and integral bounds stated in `PairMixedContourData` and `PairMainContourData`. It evaluates the pole contribution during the rectangle shift. [PairContourErrors.lean](../LegendreConjecture/PairContourErrors.lean) absorbs the separate error terms uniformly over the retained scales. The analytic inputs in those two structures remain premises.

The second premise is open. Under RH the zeta-ratios hypothesis of [Proposition A.4](https://arxiv.org/html/2611.18825v1#A1) would give it by the Cauchy estimate (5.6) with radius $1/100$ and shift range $|r|\le16\pi\log H$. The uniform error would be $o(H)$ over an interval of length $32\pi\log H$. The paper's undifferentiated error and $E_H$ are different quantities. [PairRatioDifferentiation.lean](../LegendreConjecture/PairRatioDifferentiation.lean) differentiates the actual ratios integral. [PairEulerDerivative.lean](../LegendreConjecture/PairEulerDerivative.lean) differentiates the unswapped Euler product, and [PairCauchy.lean](../LegendreConjecture/PairCauchy.lean) handles the swapped term and two Cauchy estimates. Integrating the resulting bound over the shift range gives the claimed $L^1$ estimate. The analytic properties of the continued main term and the uniform undifferentiated error are separate inputs. [RatioTransfer.lean](../LegendreConjecture/RatioTransfer.lean) combines the two implications at all retained dyadic heights to give eventual Legendre under RH and these inputs. See the [variance route](24-local-variance.md) for a different sufficient condition with a fixed starting index.
