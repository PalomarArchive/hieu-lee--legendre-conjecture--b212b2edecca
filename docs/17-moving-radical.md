# Three moving shifts from four-term abc

Write $R=\operatorname{rad}(x(x+p)(x+p+q))$, where $x,p,q$ are positive integers and $p+q\le K$, $K\ge3$. We want a single exponent $C$ such that

$$
x^7\le (K+1)^C R^4.
$$

This gives the [three-shift inequality](../LegendreConjecture/MovingRadical.lean) by sorting the shifts and taking $x=N+\min_i d_i$. The constant must be independent of both gaps, even when their ratio varies. The argument below uses classical abc and the four-term case of [sharp higher abc](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63), both over the rationals. The [replay driver](../scripts/verify_openai_inputs.sh) uses [solution exports](https://math.mit.edu/~drew/abc/#SharpHigherABC).

## The quadratic identity

Put $d=p+q$, $y=x+p$, $z=x+d$, and $c=pqd$. The four nonzero integers
$$
(qx^2,\ pz^2,\ -dy^2,\ -c)
$$
sum to zero. The quadratic and linear terms cancel, leaving a last coordinate bounded by $K^3$. The logarithmic projective height is at least $\log(qx^2)-\log c$, by comparing the first and last coordinates. Every coordinate divides $c(xyz)^2$ in absolute value. Thus the logarithmic radical of the tuple is at most $\log(cR)$.

Use higher abc with $\varepsilon=1/8$. Outside the zero set of a fixed nonzero homogeneous polynomial $P$ in the first three coordinates, we get
$$
16\log x\le 9\log R+51\log(K+1)+O(1).
$$
Since $7/4<16/9$ and $K+1\ge4$, increasing the exponent of $K+1$ gives the desired inequality. The [height](../scripts/upstreams/checked/RationalHeight.lean) and [prime support](../scripts/upstreams/checked/RationalSupport.lean) estimates enter the [four-term inequality](../scripts/upstreams/checked/RationalFour.lean).

## What happens on the exceptional hypersurface

Remove all factors of the first coordinate from $P$, obtaining $Q$. The first coordinate is nonzero at the point in question. Homogeneity and the choice of $Q$ imply that $Q(0,1,T)$ is a nonzero univariate polynomial. It therefore has only finitely many rational roots. See [ExceptionalDirections.lean](../scripts/upstreams/checked/ExceptionalDirections.lean).

Suppose $Q(qx^2,pz^2,-dy^2)=0$. Clear the denominators of $Q$ once and reduce the arguments modulo $x$. The integer obtained by evaluating the cleared polynomial at
$$
(0,\ pd^2,\ -dp^2)
$$
is divisible by $x$. Each coordinate is bounded in absolute value by $K^3$. If the integer is nonzero, [the polynomial bound](../scripts/upstreams/checked/PolynomialResidue.lean) gives $x\le(K+1)^A$ for a fixed $A$, which suffices.

Otherwise $-p/d$ is one of the finitely many roots of $Q(0,1,T)$. Write $p=ur$, $q=vr$ with $u,v$ coprime. The reduced denominator of $-p/d$ is exactly $u+v$. Hence $u+v\le D$ for a single fixed $D$, even though $r$ may be arbitrarily large.

## Closing the finite set of directions

For $s=u+v$ compare $y^s$ with $x^v z^u$. The function
$$
f(t)=(y-ut)^v(y+vt)^u
$$
has derivative $-uvs\,t(y-ut)^{v-1}(y+vt)^{u-1}$. Applying the mean value theorem between $0$ and $r$ gives
$$
0<G=y^s-x^v z^u\le uvs\,r^2 z^{s-2}\le (K+1)^{D+3}y^{s-2}.
$$
This [power gap](../LegendreConjecture/SpacingGap.lean) saves two degrees. Apply classical abc to the pair after dividing by its gcd, using exponent $4D/(4D-1)$. Restoring the gcd gives
$$
y^{s(4D-1)}\le M R^{4D}G^{4D}.
$$
The exponent left after cancellation is $8D-s\ge 7D$. Taking the $D$-th root and absorbing $M$ gives the [bounded-ratio result](../LegendreConjecture/SpacingRadical.lean). The case $D<2$ contains no such positive gaps.

The [final proof](../scripts/upstreams/checked/MovingBound.lean) takes the maximum of the three exponents. This proves existence of a uniform exponent without giving a numerical value for it. The [row argument](06-square-interval-row-geometry.md) and [its Lean corollary](../scripts/upstreams/checked/RowStrip.lean) give some $\varepsilon>0$ such that for every sufficiently large $n$ and every $T\le n^{1/2+\varepsilon}$, at most three rows fail to overlap. It does not infer that any particular interval contains a prime.
