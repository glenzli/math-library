# Chapter 58 — Reconstructing Simplicial Abelian Groups: Dold–Kan

Normalization leaves intersections of face kernels. It would not be reversible without a way to reconstruct faces and degeneracies. The preceding chapter labeled each degenerate summand by a surjection. Here we start with the summands and follow what an arbitrary simplex map omits. There are only three possibilities for each coordinate: omit nothing, omit only zero, or omit something else. Two successive omissions of zero account for the condition that the chain differential squares to zero.

## 58.1 Build the summands and prescribe the faces

Use the universes and notation of the [preceding chapter](57_normalized_simplicial_chains_and_degeneracies.md). In $\mathbf{Ch}_{\ge0}(\mathbf{Ab}_{\mathcal U})$, objects are nonnegative chain complexes $(C_k,\partial_k)$, with $C_{-1}=0$, and morphisms are degree-zero maps commuting with the differentials. This ordinary category is $\mathcal V$-small and locally $\mathcal U$-small. The group in degree $n$ is
$$
\Gamma(C)_n=\bigoplus_{\pi:[n]\twoheadrightarrow[k]} C_k
\tag{58.1}
$$
We say “the $\pi$-summand” to distinguish the copies of a group: $\pi$ is a label, not a group element.

**Definition 58.1.** For $\alpha:[m]\to[n]$, the unique order-preserving surjection–injection factorization on the $\pi$-summand is
$$
\pi\circ\alpha=\iota\circ\tau,\qquad
\tau:[m]\twoheadrightarrow[\ell],\quad
\iota:[\ell]\hookrightarrow[k],
$$
and we send this summand to the $\tau$-summand in degree $m$ by the map $J_C(\iota):C_k\to C_\ell$ given by
$$
J_C(\iota)=
\begin{cases}
\operatorname{id}_{C_k},&\iota\text{ is the identity},\\
\partial_k,&\iota\text{ omits only }0,\\
0,&\text{otherwise}.
\end{cases}
\tag{58.2}
$$
In the second case $\ell=k-1$. If different coordinates land in the same $\tau$-summand, add their contributions. A chain map $g:C\to C'$ acts as $g_k$ on every $\pi$-summand, which commutes with each line of (58.2).

**Proposition 58.2.** These formulas define a functor $\Gamma:\mathbf{Ch}_{\ge0}(\mathbf{Ab}_{\mathcal U})\to\operatorname{Fun}(\Delta^{\operatorname{op}},\mathbf{Ab}_{\mathcal U})$.

**Proof.** For the identity simplex map, no change occurs. Given $\beta:[q]\to[m]$, factor first $\pi\alpha=\iota\tau$ and then $\tau\beta=\iota'\tau'$. The combined factorization is $\pi\alpha\beta=(\iota\iota')\tau'$. Thus one needs $J_C(\iota\iota')=J_C(\iota')J_C(\iota)$. If either injection is the identity, this follows from the definition. If both are nonidentities, their composite omits at least two positions, so the left side is zero. On the right, either a factor is zero or there are two consecutive differentials, which also give zero. This proves compatibility under composition. The coordinatewise action of a chain map gives natural transformations and preserves their compositions.

## 58.2 Normalization recovers the identity summand

**Theorem 58.3 (Dold–Kan for abelian groups).** The normalized chain functor $C^{\mathrm{nor}}$ and $\Gamma$ are inverse equivalences of ordinary categories. Explicitly, there are natural isomorphisms
$$
C^{\mathrm{nor}}(\Gamma(C))\cong C,\qquad
\Gamma(C^{\mathrm{nor}}(X))\cong X .
$$

**Proof.** First take $\Gamma(C)$. On the identity summand in degree $n$, apply the face with index $i$, namely $d_i$, where $i\ge1$. The injection omits $i$, so the coordinate map is zero. The zeroth face goes to the identity summand one degree lower and acts there by $\partial_n$. Thus the identity summand embeds in the normalized group with the correct differential. A degeneracy acts by precomposition with some $\sigma^j$, producing a nonidentity surjection and acting on the coefficient by the identity. Conversely, a nonidentity surjection factors through a $\sigma^j$, so the corresponding summands make up the degenerate group. The preceding chapter gives the normalized group as a complement to the degenerate group. Since the identity summand is itself such a complement and lies inside the normalized group, the two coincide. This gives the first isomorphism, natural in chain maps.

For any simplicial abelian group $X$, the proposed isomorphism in degree $n$ is (57.2), sending the normalized $\pi$-summand to $X_n$ by $X(\pi)$. It remains to check every structure map $\alpha:[m]\to[n]$, not just the degrees. With the factorization above and a normalized element $x$,
$$
X(\alpha)X(\pi)(x)=X(\pi\alpha)(x)=X(\tau)X(\iota)(x).
$$
If $\iota$ is the identity or omits only zero, this is exactly (58.2). Otherwise, $\iota$ omits some positive position $j$ and factors as $\delta^j\circ\iota''$. Hence $X(\iota)(x)=X(\iota'')d_jx=0$. This verifies all the structure maps. Naturality in $X$ follows because the components are assembled from $X(\pi)$, and the degreewise isomorphism is therefore a simplicial isomorphism.

The statement concerns ordinary categories, not an equivalence obtained only after taking homology. The groups' addition and the direct sums are essential; the argument does not reconstruct arbitrary simplicial sets from chain complexes. See the [Stacks Project theorem](https://stacks.math.columbia.edu/tag/019G) for the general abelian-category statement and [Dold's early account](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/dold6.pdf#page=2) for historical context.

## 58.3 Reading the faces in low degrees

Take a complex concentrated in degrees $1,0$, with $C_1=C_0=\mathbb Z$ and $\partial_1$ multiplication by an integer $a$. In degree one, the constant surjection and the identity give $\Gamma(C)_1=\mathbb Z\oplus\mathbb Z$. Write the constant coordinate as $x$ and the identity coordinate as $z$. Then
$$
d_0(x,z)=x+az,\qquad d_1(x,z)=x.
$$
Thus the $z$-coordinate is normalized and the zeroth face recovers the original differential. Changing $a$ does not change the degreewise group isomorphism types, but it changes the faces.

## Exercises

[See this chapter's solutions](SOLUTIONS.md#chapter-58)

<div data-mb-exercise="ct-58-1">

**Exercise 58.1.** If $C$ is $G$ in degree zero and zero otherwise, compute all the structure maps of $\Gamma(C)$ and verify its normalization.

</div>

<div data-mb-exercise="ct-58-2">

**Exercise 58.2.** Use the two-term complex of §58.3. In degree two, order the three nonzero coordinates by the constant surjection, $\sigma^0=(0,0,1)$, and $\sigma^1=(0,1,1)$. Compute its three faces and the two degeneracies from degree one to degree two.

</div>

<div data-mb-exercise="ct-58-3">

**Exercise 58.3.** Suppose $C_2=G$ and all other degrees vanish. Write $\Gamma(C)_0,\ldots,\Gamma(C)_3$, identify the degenerate coordinates, and state where the normalized group is nonzero.

</div>

<div data-mb-exercise="ct-58-4">

**Exercise 58.4.** Take $\mathbb Z$ in degrees $2,1,0$ and set both proposed differentials to the identity. This is not a chain complex. Apply (58.2) formally and exhibit a simplicial identity that fails.

</div>

<div data-mb-exercise="ct-58-5">

**Exercise 58.5.** Compare the zero complex with $\mathbb Z\xrightarrow{\operatorname{id}}\mathbb Z$ in degrees one and zero. They have the same homology. Are their images under $\Gamma$ isomorphic? Why does this not contradict Theorem 58.3?

</div>
