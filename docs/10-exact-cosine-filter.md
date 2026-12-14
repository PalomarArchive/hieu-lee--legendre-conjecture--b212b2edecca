# Exact one-sided averages and recovery of the prime count

Under RH, [CosineTransfer.lean](../LegendreConjecture/CosineTransfer.lean) proves that Legendre's conjecture is equivalent to $Z_n<M_n$ for every $n\ge2$. The strict inequality remains open. The proof specializes the [positive-axis formula](19-positive-axis-formula.md) to the compact cosine test in this note.

## One nonnegative vertical weight

Let $n\ge2$, $I=(n^2,(n+1)^2)$, $x=n(n+1)+1/2$, $w=\log((n+1)^2/x)$ and $v_m=\log(m/x)$. The integers with $|v_m|<w$ are exactly those in $I$. Indeed the lower real endpoint $x^2/(n+1)^2$ lies strictly between $n^2$ and $n^2+1$. No integer has $v_m=0$.

Use $\operatorname{sinc}(z)=\sin(z)/z$, with value one at zero. For $z\ge0$ put
$$
 Q(z)=\begin{cases}
 1-3z/2 & 0\le z\le1/2,\\
 (1-z)^2/(2z)&1/2<z\le1,\\
 0&z>1 .
 \end{cases}
$$
Let $J$ contain precisely the proper prime powers in $I$. Define
$$
 R(v)=\prod_{j\in J}\operatorname{sinc}^2(\pi v/v_j),\qquad
 K(t)=\int_0^1 Q(z)R(wz)\cos(tz)\,dz .
$$
The set $J$ can be formed by taking integer powers of primes at most $n$. No knowledge of primes above the lower square is required.

**Arithmetic separation.** $R(v_j)=0$ for $j\in J$ and $R(v_p)>0$ for every prime $p\in I$. Otherwise $p/x=(j/x)^k$ for some nonzero integer $k$. Since $2x$ is odd, the 2-adic valuation of the left side is one and that of the right side is $k(1+\nu_2(j))$. Thus $k=1$ and $p=j$, an impossibility. [PrimePowerFilter.lean](../LegendreConjecture/PrimePowerFilter.lean) checks the separation and the prime-detection equivalence.

**Vertical sign.** With the empty product, the kernel $K_0$ has
$$
 K_0'(t)=-2(1-\cos(t/2))^2/t^3\qquad(t\ne0).
$$
This follows by integrating $zQ(z)\sin(tz)$ on the two pieces. Multiplication by each sinc is convolution in $t$ with the uniform probability on $[-A_j,A_j]$, $A_j=\pi w/|v_j|$. This follows by averaging $\cos((t+s)z)$ over $s$. The squared factor uses two such convolutions. The derivative of the box average of a continuous function $g$ is $(g(t+A)-g(t-A))/(2A)$. Evenness and monotonic decrease on the positive half-line therefore persist. By the Riemann–Lebesgue lemma the limit at infinity is zero. In particular
$$
 K(wV-b)-K(wV+b)\ge0 \qquad (V,b\ge0).
$$
[VerticalWeight.lean](../LegendreConjecture/VerticalWeight.lean) proves the derivative, shape and box-averaging facts. Lean defines $K$ through the box averages.

## The exact identity

Count zeta zeros with analytic multiplicity and put $C(V)=\sum_{0<\gamma\le V}\cos(\gamma\log x)$. For real $b$ define
$$
 \begin{aligned}
 P_b(v)&=Q(|v|/w)R(v)\, b\operatorname{sinc}(bv/w),\\
 M_b&=\int_{-w}^w P_b(v)
 \left(e^{s/2}-\frac{e^{-s/2}}{e^{2s}-1}\right)dv,\qquad s=\log x+v,\\
 Z_b&=2w^2\int_0^\infty C(V)\,[K(wV-b)-K(wV+b)]\,dV .
 \end{aligned}
$$
Here the formula for $s$ specifies the variable inside the integral. Under RH,
$$
 D(b):=M_b-Z_b
  =\sum_{m\in I\cap\mathbb N}
  \frac{\Lambda(m)}{\sqrt m}P_b(v_m). \tag{1}
$$

To verify (1), use the log-axis test $F(s)=P_b(s-\log x)$ with angular Fourier transform $\int F(s)e^{its}ds$. Its support is compact in $(0,\infty)$, it is continuous and piecewise smooth, and its derivative has bounded variation. Two integrations by parts give decay $O_{n,b}((1+|t|)^{-2})$ in fixed horizontal strips. One may also convolve in $s$ with smooth compactly supported approximate identities, staying off zero, and pass to the limit by this bound. The pole and the sum of the trivial-zero terms give exactly $M_b$. The contribution of the two ordinates $\pm\gamma$ is
$$
 4w\cos(\gamma\log x)\int_0^1 Q(z)R(wz)\,b\operatorname{sinc}(bz)\cos(w\gamma z)\,dz .
$$
Integrating the definition of $K$ from $\gamma$ to a finite cutoff $H$ shows that
$$
 \int_\gamma^\infty [K(wV-b)-K(wV+b)]\,dV
 =\frac2w\int_0^1 Q(z)R(wz)b\operatorname{sinc}(bz)\cos(w\gamma z)\,dz .
$$
The term at $H$ tends to zero by Riemann–Lebesgue. The derivative formula and finitely many box averages give $K'(t)=O_n(|t|^{-3})$ at infinity. With the zero count $O(V\log(2+V))$ this justifies absolute interchange in $Z_b$. Pairing the ordinates now gives (1).

For $b=1$, [CosineResidues.lean](../LegendreConjecture/CosineResidues.lean) and [CosineSummability.lean](../LegendreConjecture/CosineSummability.lean) justify smoothing the continuous test and passing to the limit. The transform has quadratic decay from integration by parts on four pieces. [CosinePrimitive.lean](../LegendreConjecture/CosinePrimitive.lean) evaluates the difference of the two kernel tails. [CosineCumulative.lean](../LegendreConjecture/CosineCumulative.lean) identifies the paired residue sum with the cumulative integral $Z_n$ under RH.

**At $b=1$ every surviving weight is strictly positive.** Therefore $Z_1\le M_1$, with equality exactly on a prime-free interval. The zero integral has nonnegative weights on the cumulative cosine sum. There is no proper-power error, limiting cutoff, or finite-prefix assumption in this equivalence. The case $n=1$ uses the prime 2. The sign of the kernel alone cannot prove strictness. Adding the same squared sinc factors for every interior integer preserves the sign proof but forces equality even in intervals full of primes.

## Counting by rank

Let $u_m=v_m/w$, $y_m=\cos u_m$ and $a_m=\Lambda(m)Q(|u_m|)R(v_m)\operatorname{sinc}(u_m)/\sqrt m$. Write $Pf(b)=(f(b+1)+f(b-1))/2$ for the averaging operator. The sine addition formula gives
$$
 (P^k D)(1)=\sum_{m\in I\cap\mathbb N} a_m y_m^k.
$$
The oddness of $D$ implies that the first $k+1$ positive integer samples suffice. Form the $2n$ by $2n$ matrix $H_{ij}=(P^{i+j}D)(1)$ with indices starting at zero. Its factorization is $V^\top\operatorname{diag}(a_m)V$, where $V_{mi}=y_m^i$. Equal nodes would imply equal or opposite log offsets. Opposite offsets give $mm'=x^2$, impossible since $x^2$ is not an integer. Thus the Vandermonde matrix is invertible and
$$
 \operatorname{rank}H=\pi((n+1)^2)-\pi(n^2).
$$
This uses $4n-1$ exact samples of $D$. Each zero integral uses the full spectrum. Finite samples do not mean finitely many zeros. The matrix may be ill-conditioned in floating point.

[CosineSamples.lean](../LegendreConjecture/CosineSamples.lean) proves the finite sampling rule. [CosineMomentRank.lean](../LegendreConjecture/CosineMomentRank.lean) proves the arithmetic rank identity unconditionally. [PrimeCountFromSamples.lean](../LegendreConjecture/PrimeCountFromSamples.lean) joins them for an odd function satisfying the sample identities (1) at those positive integers. [CosineRankTransfer.lean](../LegendreConjecture/CosineRankTransfer.lean) uses the full residue sum to supply these samples. The rank theorem in [CosineTransfer.lean](../LegendreConjecture/CosineTransfer.lean) requires only $n\ge2$. It uses zeros with their real parts and multiplicities. The cumulative cosine representation under RH above is used for the strict comparison at $b=1$.

## Removing repeated filter zeros

A squared sinc suppresses frequencies near every integer multiple of its target. At $n=18$ the power $7^3=343$ lies just $1/2$ above $x$. This makes the squared sinc very small at several prime offsets. An alternative is
$$
 H_*(r)=1+\operatorname{sinc}(\pi r)+\frac{3\pi}{2}\operatorname{sinc}(3\pi r/2),
 \qquad H(r)=H_*(r)/H_*(0).
$$
[IsolatedFilter.lean](../LegendreConjecture/IsolatedFilter.lean) proves $H_*(r)\ge\min(1,(|r|-1)^2)/10$ with zeros exactly at $\pm1$. The useful cancellation for $r>0$ is
$$
 rH_*(r)=(r-1)-\sin(\pi(r-1))/\pi+1-\cos(3\pi(r-1)/2).
$$
Replace $R$ by $\prod_{j\in J}H(v/v_j)$. On the vertical side each step is a convex combination of the identity and two box averages, preserving all the sign properties. No prime can be lost since $v_p=\pm v_j$ would give $p=j$ or $pj=x^2$. This variant of (1) is on paper.

## Numerical normalization check

Run `OPENBLAS_NUM_THREADS=1 python3 scripts/check_exact_cosine.py /path/to/database_odlyzko_zeta-20061209.tar.bz2` with Python 3.11+, NumPy, SciPy and SymPy. The [archive and checksum](09-one-sided-zeros.md#numerical-check-of-the-open-condition) are shared with the earlier scan. The test evaluates the paired zero transform for 12,000 positive ordinates and compares it with a direct prime sum. A second quadrature order checks numerical stability separately from the unbounded spectral tail. At $n=18$ the prime-side values are approximately $0.0000416143$ and $0.0842111$ for the squared and isolated filters. The residuals are about $-0.0000150$ and $-0.0000148$ respectively. The test does not certify the infinite sum.
