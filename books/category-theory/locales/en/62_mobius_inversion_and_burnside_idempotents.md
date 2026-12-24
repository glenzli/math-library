# Chapter 62 — Integral Mark Congruences and Rational Burnside Idempotents

Assigning a fixed-point count to each subgroup need not produce the counts of any single finite group action. The problem is not whether the individual numbers are integers. A point fixed by a larger subgroup must also have been counted for each smaller subgroup it contains. Remove those overlaps to count points with a specified exact stabilizer, then look at the size in which these points can occur in an orbit. That gives the integral criterion. The same inversion over the rationals gives an idempotent with mark one at just one conjugacy class of subgroups.

## 62.1 Separate fixed points by their exact stabilizers

Let $G$ be a finite group. Temporarily keep every actual subgroup rather than its conjugacy class, ordered by inclusion. For a finite $G$-set $X$ write $s_H(X)=|\{x\in X:G_x=H\}|$. Being fixed by $H$ is equivalent to having stabilizer containing $H$, so
$$
 \Phi_H([X])=\sum_{K\ge H}s_K(X).
\tag{62.1}
$$
One cannot simply sum over conjugacy classes in this equation: several actual subgroups in a class might contain $H$, or only some of them might do so.

On any finite poset define the Möbius coefficients by $\mu(H,H)=1$, and for $H<K$ set
$$
 \mu(H,K)=-\sum_{H\le L<K}\mu(H,L).
\tag{62.2}
$$
Use zero if the indices are not comparable, or are in the reverse order. Write $\zeta(H,K)=\mathbf 1_{H\le K}$ as a triangular matrix using a linear extension of the order. Equation (62.2) is exactly $\mu\zeta=I$. Since $\zeta$ has diagonal entries one, it is invertible over the integers, so also $\zeta\mu=I$. Both multiplication identities hold. Applying the inverse to (62.1) yields
$$
 s_H(X)=\sum_{K\ge H}\mu(H,K)\Phi_K([X]).
\tag{62.3}
$$

**Theorem 62.1 (criterion for integral marks).** Let $(u_H)_{H\le G}$ be a conjugation-invariant family of integers. Define
$$
 z_H=\sum_{K\ge H}\mu(H,K)u_K,\qquad n_H=[N_G(H):H].
\tag{62.4}
$$
It is the mark vector of a virtual orbit class exactly when $z_H$ is divisible by $n_H$ for every subgroup. To obtain a genuine finite action, also require $z_H/n_H\ge0$.

**Proof.** In a transitive orbit isomorphic to $G/H$ the points with exact stabilizer $H$ are the cosets from the normalizer, numbering $n_H$. A transitive orbit of any other type contains no such points. Even on formal differences, $s_H$ is therefore $n_H$ times the coefficient of $[G/H]$, and (62.3) proves necessity.

Conversely, the coefficients in (62.2) are invariant under the poset isomorphisms given by subgroup conjugation, so $z_H$ depends only on the conjugacy class. For each class $[H]$ take $z_H/n_H$ copies of its transitive orbit, allowing formal differences. The resulting class has exact-stabilizer counts equal to the whole family $z_H$. Then (62.1), or the matrix identity $\zeta\mu=I$, recovers $u_H$. The orbit decomposition is unique and can use genuine orbits exactly when all its coefficients are nonnegative. $\square$

## 62.2 Put a one in a single mark coordinate

Let $A_{\mathbb Q}(G)=\mathbb Q\otimes_{\mathbb Z}A(G)$. By Theorem 61.2, each mark coordinate of any idempotent takes value zero or one and every such vector has a unique idempotent preimage. Selecting just one nonzero coordinate gives a primitive idempotent, meaning one that cannot split into a sum of two nonzero orthogonal idempotents. Conversely an idempotent with at least two nonzero coordinates can be split by separating coordinates and is not primitive.

**Theorem 62.2 (the subgroup-interval idempotent formula).** The primitive idempotent with a one at the coordinate for $[H]$ is
$$
 e_{[H]}=\frac1{|N_G(H)|}\sum_{K\le H}|K|\mu(K,H)[G/K].
\tag{62.5}
$$
The sum still runs over all actual subgroups of $H$, even when several have the same orbit type.

**Proof.** Substituting (61.3) into (62.5) gives the following mark at subgroup $L$:
$$
 \frac1{|N_G(H)|}\sum_{g\in G}
     \sum_{g^{-1}Lg\le K\le H}\mu(K,H).
\tag{62.6}
$$
If $g^{-1}Lg\not\le H$ the inner sum is empty. Otherwise $\zeta\mu=I$ makes that sum one precisely when $g^{-1}Lg=H$ and zero in all other cases. If one $g_0$ satisfies this equality, all the solutions form $g_0N_G(H)$; if there is none, the two subgroups are not conjugate. Thus (62.6) gives one exactly when $[L]=[H]$ and zero elsewhere. The mark isomorphism identifies the displayed sum with the required idempotent. $\square$

## 62.3 Three subtractions and a normalization

Continue with $G=S_3$ and the notation $R,X,Y,\mathbf 1$ from the preceding chapter. Beneath the top subgroup $G$ the three order-two subgroups have $\mu(C_2,G)=-1$, and the unique order-three subgroup has $\mu(C_3,G)=-1$. Starting at the bottom $1$, (62.2) gives $\mu(1,G)=3$. Hence (62.5) expands to
$$
 e_{[G]}=\mathbf 1-X-\tfrac12Y+\tfrac12R .
\tag{62.7}
$$
There are three order-two subgroups, whose orbit terms total $-6X$ before normalization. A single conjugacy representative would not give the Möbius sum. Formula (61.5) checks directly that the resulting mark vector is $(0,0,0,1)$. Thus even when all marks of an idempotent are integers, its orbit coefficients need not be integers. Gluck's [original paper on Burnside algebra idempotents](https://doi.org/10.1215/ijm/1256047365) applies this rational decomposition further; we do not infer a classification of integral idempotents for general groups.

## Exercises

[See the solutions](SOLUTIONS.md#chapter-62)

<div data-mb-exercise="ct-62-1">

**Exercise 62.1.** Find all integral mark congruences for $G=C_4$ and explain which Möbius coefficient vanishes in the calculation.

</div>

<div data-mb-exercise="ct-62-2">

**Exercise 62.2.** For $G=C_2\times C_2$ write $L_1,L_2,L_3$ for its three order-two subgroups. Compute $e_{[G]}$ from (62.5) and directly check its marks at those subgroups and at the trivial subgroup.

</div>

<div data-mb-exercise="ct-62-3">

**Exercise 62.3.** For $G=S_3$ compute $e_{[C_2]}$ and $e_{[C_3]}$, and use their marks to prove orthogonality.

</div>

<div data-mb-exercise="ct-62-4">

**Exercise 62.4.** Restrict the following idempotents for $G=S_3$: $e_{[G]}, e_{[C_2]},e_{[1]}$, to $C_2$. In each case identify zero or the resulting rational primitive idempotent.

</div>

<div data-mb-exercise="ct-62-5">

**Exercise 62.5.** Show that $A(C_p)$ for prime $p$ has only two integral idempotents but four rational idempotents.

</div>
