# The positive-axis explicit formula

Let $F:\mathbb R\to\mathbb R$ be smooth and compactly supported, with $F(y)=0$ for $y\le0$. Write
$$
 W(s)=\int_{\mathbb R}F(y)e^{(s-1/2)y}\,dy.
$$
The theorem [guinand_weil](../LegendreConjecture/GuinandWeil.lean) gives
$$
 \sum_{m\ge1}\frac{\Lambda(m)}{\sqrt m} F(\log m)
 =\Re W(1)-\sum_{\zeta(\rho)=0}m_\rho\Re W(\rho).
$$
It counts **all** distinct zeros with analytic multiplicity $m_\rho$, including the negative even integers. The real residue series is absolutely summable. This statement does not assume RH. The restriction to the positive log axis keeps the pole, trivial zeros and positive prime powers in the displayed form.

## Two evaluations of the contour integral

Integrate $-(\zeta'/\zeta)W$ counterclockwise around the circle of center $2-R$ and radius $R$, then divide by $2\pi i$. Every such circle touches the line of absolute convergence at $2$. Each fixed singularity of the logarithmic derivative eventually lies in its interior.

1. [Local factorization](../LegendreConjecture/ZetaPrincipalPart.lean) gives a simple principal part with coefficient $+1$ at one and $-m_\rho$ at a zero. The [finite residue theorem](../LegendreConjecture/CircleResidues.lean) subtracts the principal parts and applies Cauchy's formula. [Summability](../LegendreConjecture/ResidueSummability.lean) follows from fourth-power decay of the transform and a quadratic disk count. This permits the limit of the [real parts of the circle integrals](../LegendreConjecture/ZetaCircles.lean).
2. Parametrize the circle by $s_R(u)=2+R(e^{-2\pi i u/R}-1)$, with $|u|\le R/2$. The negative sign in the exponent reverses orientation and the derivative contributes a second minus sign. For fixed $u$ the point tends to $2-2\pi i u$. The chord obeys $|s_R(u)-2|\ge |u|$. On the selected circles below, [rapid transform decay](../LegendreConjecture/LogTransformDecay.lean) absorbs the eighth-power bound on the logarithmic derivative and leaves an integrable multiple of $(1+|u|)^{-2}$. [Dominated convergence](../LegendreConjecture/TangentLimit.lean) yields the vertical integral. [Fourier inversion](../LegendreConjecture/VerticalInversion.lean) applied to $e^{3y/2}F(y)$ and the absolutely convergent von Mangoldt series evaluates it as the prime-power sum.

## Why suitable circles exist

The proof of [good_circles](../LegendreConjecture/ZetaCircleBound.lean) is independent of the test function. It needs a polynomial bound in the chord length, since a bound in the radius alone could grow even for fixed $u$.

The regularized function $f(s)=(s-1)\zeta(s)$, with $f(1)=1$, satisfies $\log |f(s)|\le C(1+|s|)^2$ away from its zeros. The proof uses [second differences](../LegendreConjecture/ZetaStripGrowth.lean) in the strip $-1/4\le\Re s\le1/2$, the [Dirichlet series](../LegendreConjecture/ZetaAbsolute.lean) for $\Re s\ge5/4$, and the [functional equation](../LegendreConjecture/ZetaGrowthTransfer.lean) elsewhere.

For $r\ge2$, Jensen's formula on the disk of radius $20r$ about $2$ gives [total multiplicity](../LegendreConjecture/ZetaDiskMass.lean) $O(r^2)$ within radius $16r$. Remove those zeros from $f$. The maximum principle bounds the remaining factor on the larger disk. Its center value has logarithm bounded below by $-O(r^3)$. The [Borel–Carathéodory and Cauchy estimates](../LegendreConjecture/DiskLogDerivative.lean) now bound its logarithmic derivative on the disk of radius $4r$.

For a pole $p$ with $\Re p\le1$ the unique radius placing it on our circle is $|p-2|^2/(2(2-\Re p))$. A [finite grid](../LegendreConjecture/TangentAvoidance.lean) supplies some $R\in[r,2r]$ with the whole circle at distance $\gg r^{-2}$ from all the removed zeros and the pole at one. Restoring the factors costs $O(r^4)$. When $\Re s<5/4$, the circle identity $|s-2|^2=2R(2-\Re s)$ absorbs this cost into $O((1+|s-2|)^8)$. Absolute convergence gives a uniform bound on the remaining arc.

## Square centers and the remaining obstruction

At $n\ge4$, take $x=n^2+n+1/2$, $T=n+2$, $v=y-\log x$ and
$$
 F(y)=\eta(v)\frac{t}{\pi}\operatorname{sinc}(tTv).
$$
[SquareTest.lean](../LegendreConjecture/SquareTest.lean) checks the test conditions and the finite arithmetic sum. The [trivial zeros](../LegendreConjecture/TrivialMultiplicity.lean) are simple and their transforms sum by a [geometric series](../LegendreConjecture/TrivialResidues.lean). Under RH, the remaining zeros are on the critical line, and reflection pairs the positive and negative ordinates with equal multiplicities. The [specialized formula](../LegendreConjecture/SquareExplicitFormula.lean) follows with exactly the cosine phases used in the project.

The [dyadic energy bound](18-dyadic-cancellation.md) then gives $O(\log^2 N)$ empty square intervals per block under RH. This count can grow with $N$. The argument still allows isolated exceptions.

## A shrinking margin

A fixed saving below $1/2$ in the signed average $Q_n$ would yield many primes at every large anchor. The [shrinking-margin theorem](../LegendreConjecture/ShrinkingMargin.lean) needs less. For an empty square interval containing at most two proper prime powers, their total von Mangoldt weight is at most $4\log(n+1)$. The cost of sharpening the explicit formula, multiplied by the anchor, is also $O(\log(n+1))$. Consequently there is a fixed $K>0$ such that, under RH, each such empty interval with $n\ge4$ satisfies
$$
 \frac{n(1/2-Q_n)}{\log(n+1)}\le K .
$$
The [checked inputs](16-checked-inputs.md) supply RH and, from abc, the two-power bound for all sufficiently large anchors. It would suffice for this ratio to tend to $+\infty$. For example, the saving $1/2-Q_n\ge\log^2(n+1)/n$ would suffice eventually. This is a sufficient condition, and the argument does not establish it. The finite prefix must also cover the starting index of any eventual proof.

The [exterior margin](20-exterior-margin.md) strengthens this implication. Under RH alone, the ratio tends to $-\infty$ as $n\to\infty$ through indices with empty intervals. This permits a small overshoot above $1/2$ in a sufficient condition.
