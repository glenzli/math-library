# Chapter 79 — The Unique Lower-Degree Data behind a Degenerate Simplex

The same two-simplex can appear through two degeneracy maps. The previous chapter computed their overlap in degree two. In arbitrary degrees it is not economical to compare many degeneracy identities one at a time. Instead, a surjective monotone map records all the repeated slots at once. Recovering the underlying nondegenerate simplex and its slot map proves that there are no extra identifications in a latching inclusion.

## 79.1 Degeneracy Records Ordered Groups of Slots

Fix a simplicial set $X:\Delta^{\mathrm{op}}\to\mathbf{Set}$. Call $x\in X_n$ degenerate if $x=X(\alpha)y$ for a nonidentity surjective monotone map $\alpha:[n]\twoheadrightarrow[p]$ and some $y\in X_p$. Otherwise it is nondegenerate. This is equivalent to lying in the image of a basic degeneracy: a nonidentity monotone surjection identifies some pair of adjacent vertices, so it factors through a single adjacent collapse followed by another surjection, and this can be repeated. The fibres of a monotone surjection are consecutive intervals. Thus $\alpha$ records whole fibres of ordered slots, not just which vertices happen to have equal values in the simplex.

For any monotone surjection $\alpha:[n]\twoheadrightarrow[p]$, choosing one element of $\alpha^{-1}(i)$ for each fibre gives a monotone section $d:[p]\to[n]$ with $\alpha d=\mathrm{id}_{[p]}$. These choices are independent because any member of an earlier fibre is less than any member of a later fibre. The proof needs not just one section but the ability to select any specified position in a fibre.

## 79.2 Eilenberg–Zilber Normal Form

**Theorem 79.1.** Every $x\in X_n$ has a unique pair consisting of a surjection $\alpha:[n]\twoheadrightarrow[p]$ and a nondegenerate $y\in X_p$ with $x=X(\alpha)y$. Uniqueness concerns both the lower simplex and the surjection.

**Proof.** If the simplex is nondegenerate, take the identity map. Otherwise remove a surjection from strictly higher to lower degree by the definition. Degree is a nonnegative integer, so after finitely many steps a nondegenerate simplex remains. Composing the accumulated surjections gives the required map.

Write $x=X(\alpha)y=X(\beta)z$, with targets $[p]$ and $[q]$ for $\alpha$ and $\beta$, and both $y,z$ nondegenerate. Fix any section $d$ of $\alpha$. Contravariance gives
$$
y=X(d)x=X(\beta d)z.
$$
Factor the monotone map $\beta d$ as a surjection followed by an injection. If the surjection is nonidentity, the right side presents $y$ as a degeneracy from strictly lower degree, a contradiction. Thus $\beta d$ is injective and $p\le q$. Exchanging the roles gives $q\le p$, so $p=q$. Now $\beta d$ is an injective monotone self-map of a finite linear order, hence the identity. Fix any $j\in[n]$ and choose the section to take value $j$ in the fibre $\alpha^{-1}(\alpha(j))$, choosing arbitrarily in the others. Since $\beta d=\mathrm{id}$, this gives $\beta(j)=\alpha(j)$. Thus $\beta=\alpha$, and applying either section gives $y=z$. $\square$

The word “any” in “any section” cannot be weakened to a convenient fixed section. A single section only tests the positions it chooses and need not determine agreement at the unchosen slots.

## 79.3 Latching Inclusions in Every Degree

**Proposition 79.1.** For every simplicial set and every $n$, the natural map $L_nX\to X_n$ is injective, with image the degenerate $n$-simplices.

**Proof.** A representative of the latching colimit is a pair $(\alpha,y)$ with a nonidentity surjection $\alpha:[n]\twoheadrightarrow[p]$ and $y\in X_p$. Its image is $X(\alpha)y$, giving exactly the degenerate elements. For injectivity, suppose two representatives give the same $x$. Write the normal decomposition of the first one's $y$ as $y=X(\eta)z$. The normal form of $x$ is then $(\eta\alpha,z)$, and $\eta\alpha$ is still a nonidentity surjection. In the latching index, from the object indexed by $\eta\alpha$ to that indexed by $\alpha$, there is exactly the factorization arrow supplied by the opposite of $\eta$. It identifies $(\alpha,y)$ with $(\eta\alpha,z)$. The other representative similarly gives the same normal form, so the two were already equal in the colimit. For $n=0$ the latching object is empty and there are no degenerate elements, as required. $\square$

For example, an $n$-simplex of the nerve $N(\mathcal C)$ is a string of $n$ composable arrows. A basic degeneracy inserts an identity arrow. An identity can be deleted to leave a lower simplex, and every degenerate string contains one. Thus nondegeneracy means that consecutive arrows are not identities, not that all vertices are distinct. A category with one object and a nonidentity endomorphism already gives a nondegenerate edge with repeated endpoints.

## 79.4 Exercises

<div data-mb-exercise="ct-79-1">

**79.1** List all sections of the surjection $\alpha:[4]\twoheadrightarrow[2]$ with value list $(0,0,1,2,2)$. Can a section be chosen that uses both positions $1$ and $4$?

</div>

<div data-mb-exercise="ct-79-2">

**79.2** Let $\alpha,\beta:[2]\twoheadrightarrow[1]$ have respective lists $(0,0,1)$ and $(0,1,1)$. If $y\in X_1$ is nondegenerate, choose a specific section to prove directly that $X(\alpha)y\ne X(\beta)y$.

</div>

<div data-mb-exercise="ct-79-3">

**79.3** Give a nondegenerate edge in the nerve of a one-object category even though its endpoints coincide. If two consecutive nonidentity arrows of that category compose to an identity, must their two-simplex in the nerve be degenerate?

</div>

<div data-mb-exercise="ct-79-4">

**79.4** For the standard simplex $\Delta[d]$, use the image factorization of a monotone map to characterize its nondegenerate $n$-simplices. Explain why none exist for $n>d$.

</div>

<div data-mb-exercise="ct-79-5">

**79.5** Does an arbitrary simplicial map take degenerate simplices to degenerate ones? Must it also preserve nondegeneracy? Give a simple counterexample and identify its degeneracy slot.

</div>
