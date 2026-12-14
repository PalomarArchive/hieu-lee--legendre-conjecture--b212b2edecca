# Exact zero data does not give Legendre

The [deletion barriers](22-extra-hypotheses.md) show that RH, in the form "$L(a,s)-1/(s-1)$ is holomorphic on $\Re s>1/2$", survives removing the weight from every interval $I_{2^k}=(4^k,(2^k+1)^2)$. That result leaves open arguments that use the zeros on the critical line themselves: their exact positions, their multiplicities, or their correlations. This page treats those arguments for general weights. A different modification of $\Lambda$ empties infinitely many square intervals, and its Dirichlet series still has exactly the singularities of $-\zeta'/\zeta$ in the half-plane $\Re s>-1/2$. That half-plane contains the whole critical strip.

The theorems named below are proved in [SpectralBarrier.lean](../LegendreConjecture/SpectralBarrier.lean) without RH and without custom axioms. The comparison with other relocations at the end of the next section is an informal remark.

## The relocation

For $k\ge2$ write $C_k=I_{2^k}$ and $h_k=2^{k+1}$. Given a weight $a:\mathbb N\to\mathbb R$, the relocated weight $a^\sharp$ (`relocateDyadic a`) removes the weight of $a$ on each $C_k$. Each point $p\in C_k$ sends half of $a(p)$ to $p-h_k$ and half to $p+h_k$. The landing points lie in $[(2^k-1)^2,4^k]$ and in $[(2^k+1)^2,(2^k+2)^2)$. Neither range meets an interval $C_j$ with $j\ge2$, because $2^k\pm1$ is not a power of two. The supports belonging to different levels $k\ge2$ are disjoint.

Let $a\ge0$ satisfy the mass bound $\sum_{m\in I_n}a(m)\le Cn$ for all large $n$. Lean proves:

* $a^\sharp\ge0$, and $a^\sharp(m)=0$ for every $m\in C_k$ with $k\ge2$ (`relocateDyadic_nonneg`, `relocateDyadic_eq_zero`, `frequently_relocate_empty`).
* $a^\sharp$ satisfies the mass bound with constant $2C$ (`massBound_relocateDyadic`).
* $\sum_{m\le x}a^\sharp(m)-\sum_{m\le x}a(m)=O(\sqrt x)$, because each level conserves mass and at most one level straddles $x$ (`relocatedMass_isBigO`).
* If $L(a,s)$ converges absolutely for $\Re s>1$, so does $L(a^\sharp,s)$ (`LSeriesSummable_relocateDyadic`), and there is a function $F$, holomorphic on $\Re s>-1/2$, with $L(a^\sharp,s)=L(a,s)+F(s)$ for $\Re s>1$. For each $\sigma_0>-1/2$ there is $K$ with $|F(s)|\le K(1+|s|)^2$ on $\Re s\ge\sigma_0$ (`spectral_relocateDyadic`).

For $\Lambda$ the last item reads $L(\Lambda^\sharp,s)=-\zeta'(s)/\zeta(s)+F(s)$ (`spectral_vonMangoldt`). So $L(\Lambda^\sharp,\cdot)$ continues meromorphically to $\Re s>-1/2$. Its poles there are the pole at $1$ and the nontrivial zeros of $\zeta$, with the same principal parts $-m_\rho/(s-\rho)$. Every property of the zeros, including RH, their multiplicities and their pair or higher correlations, is therefore a property of the singularities of $L(\Lambda^\sharp,\cdot)$ in this half-plane. Yet $\Lambda^\sharp$ carries no weight on infinitely many square intervals.

## Why the half-plane reaches $-1/2$

Write $f(t)=t^{-s}$. At level $k$ the relocation changes the Dirichlet series by
$$
d_k(s)=\sum_{p\in C_k}a(p)\Bigl(\tfrac12f(p-h_k)+\tfrac12f(p+h_k)-f(p)\Bigr).
$$
The symmetric split cancels the first-order term. For $\Re s\ge-2$ the second difference is at most $h_k^2|s||s+1|(p-h_k)^{-\Re s-2}$ (`norm_cpow_second_difference_le`). The mass on $C_k$ is $O(2^k)$ and $p-h_k\ge4^k/2$, so
$$
|d_k(s)|\ll|s|\,|s+1|\,2^{-k(1+2\Re s)},
$$
which is summable for $\Re s>-1/2$, uniformly on compact sets. Each $d_k$ is entire, and the sum $F=\sum_kd_k$ is holomorphic by locally uniform convergence.

Remark. A one-sided shift would leave a first-order term of size about $|s|4^{-k\Re s}$ and so reach only $\Re s>0$. For any nonnegative relocation of the weight at a source point, the second-order Taylor coefficient is the second moment of the displacements, which is positive. So relocation alone cannot cancel the second-order term. Going further left would also require removing weight from neighboring intervals. Such constructions are not formalized here.

## What the barrier excludes

Say that $a$ is spectrally equivalent to $b$ if both Dirichlet series converge absolutely on $\Re s>1$ and their difference there extends holomorphically to $\Re s>-1/2$ with the polynomial growth above (`SpectrallyEquivalent`). The theorem `spectral_barrier` produces a weight $a$ spectrally equivalent to $\Lambda$ with $a\ge0$, the mass bound with constant $400$, global error $O(\sqrt x)$ relative to $\psi$, and infinitely many square intervals carrying no weight. The abstract form `not_forall_prime_mass_of_spectrallyEquivalent` says that no implication from these properties to positive prime mass in every large square interval holds for all weights.

An argument for Legendre therefore cannot use the zeros of $\zeta$ only through contour shifts that stay in $\Re s>-1/2$, together with the mass bound and a global error bound of size $\sqrt x$. The repository's zero-side criteria do not have this form. They rest on the [Guinand–Weil formula](19-positive-axis-formula.md), which uses the functional equation of $\zeta$ on the whole line and is an exact identity for $\Lambda$. For $\Lambda^\sharp$ the same formula acquires an extra term coming from $F$. For a test function $\varphi$ supported in $C_k$, that term equals $-\sum_{m\in C_k}\Lambda(m)\varphi(m)$, because $\Lambda^\sharp$ vanishes on $C_k$. When $\varphi=1$ on $C_k$ this is minus the whole weight of $\Lambda$ on $C_k$. So a proof through zeros needs information that distinguishes $\Lambda$ from $\Lambda^\sharp$ beyond the preserved singularities and bounds. The exactness of the explicit formula, which carries the functional equation, is one such source. Arithmetic structure that $\Lambda^\sharp$ lacks, such as support on prime powers or an Euler product, is another.

## Limits

As in the [deletion barriers](22-extra-hypotheses.md#limits), the statements concern general weights. They do not show that RH or any statistic of the zeros fails to imply Legendre for the actual primes. The weight $\Lambda^\sharp$ is not supported on prime powers, since the landing points $p\pm h_k$ are arbitrary integers. It also has no Euler product and no functional equation. A proof that uses either structure is not excluded.
