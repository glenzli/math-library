# Chapter 61 — From Finite Group Actions to Orbit Bases and Fixed-Point Marks

The preceding chapter counted isomorphism classes with automorphism weights to obtain the matrix of a groupoid span. Under a fixed group action, however, two sets of the same size can have very different orbits: a point might be fixed by the entire group, or sweep through the set. The ordinary cardinality, and even the cardinality of the action groupoid, cannot distinguish these possibilities. Count the fixed points of every subgroup instead. We will first show that these counts recover the orbits, then build a four-row table in which multiplication becomes coordinatewise integer multiplication.

## 61.1 Decompose the objects before group-completing disjoint union

Fix a finite group $G$ and consider finite left $G$-sets, equivalently functors from the one-object category with morphism group $G$, denoted $BG$, to finite sets. Two such functors are isomorphic precisely when there is a bijection commuting with the action. For a point $x$ write its stabilizer as $G_x=\{g\in G:gx=x\}$. The map $gG_x\mapsto gx$ is an equivariant bijection from $G/G_x$ to the orbit of $x$: images agree exactly when the two left cosets agree. Changing the orbit representative to $hx$ conjugates the stabilizer to $hG_xh^{-1}$. Conversely an equivariant bijection between transitive sets preserves point stabilizers, so the transitive sets are isomorphic exactly when their stabilizers are conjugate.

Let $\mathcal C_G$ be the set of conjugacy classes of subgroups. Every finite action is the disjoint union of its orbits, so the disjoint-union monoid is free on $[G/H]$, with one representative for each $[H]\in\mathcal C_G$. The brackets denote an equivariant isomorphism class or a subgroup conjugacy class according to their contents. Adjoining formal differences yields the free abelian group
$$
 A(G)=\bigoplus_{[H]\in\mathcal C_G}\mathbb Z\cdot[G/H].
\tag{61.1}
$$
Multiplication is Cartesian product with diagonal action. It distributes over disjoint union and hence extends uniquely to formal differences, with the singleton $[G/G]$ as unit. This commutative ring is the Burnside ring. Only nonnegative orbit coefficients describe genuine finite actions; negative coefficients are allowed for virtual classes.

**Lemma 61.1 (orbits in a product).** For subgroups $H,K\le G$,
$$
 [G/H][G/K]=\sum_{HgK\in H\backslash G/K}
 [G/(H\cap gKg^{-1})].
\tag{61.2}
$$
**Proof.** Each pair can be moved by a single group element to $(H,gK)$. The elements that keep the first coordinate at $H$ are exactly $H$; their action on the second coordinate replaces $gK$ by a coset in the same double coset. Thus double cosets index the orbits. To fix this pair an element must belong both to $H$ and to $gKg^{-1}$. Their intersection is its stabilizer, giving the formula by the orbit decomposition. $\square$

## 61.2 Fixed-point marks detect virtual orbit classes

Write $X^L=\{x\in X:\ell x=x\ \forall\ell\in L\}$. Fixed points preserve both disjoint unions and Cartesian products: a pair is fixed precisely when both coordinates are fixed. For every subgroup $L\le G$ the count $\Phi_L([X])=|X^L|$ therefore extends to a ring map. Conjugating $L$ only transports the fixed-point set by the corresponding group element. On a transitive set,
$$
 \Phi_L([G/H])=\frac{|\{g\in G:g^{-1}Lg\le H\}|}{|H|}.
\tag{61.3}
$$
Indeed, the coset $gH$ is fixed exactly when a representative satisfies the condition in the numerator, which counts each such coset $|H|$ times.

**Theorem 61.2 (injectivity of the mark map).** Assemble the counts over conjugacy classes of subgroups into
$$
 \Phi:A(G)\longrightarrow\prod_{[L]\in\mathcal C_G}\mathbb Z,
 \qquad [X]\longmapsto(\Phi_L([X]))_{[L]\in\mathcal C_G}.
\tag{61.4}
$$
This is injective and becomes a ring isomorphism after tensoring with $\mathbb Q$.

**Proof.** Order the row indices $[L]$ and the column indices $[H]$ in the same order by increasing subgroup size. Formula (61.3) gives zero when $|L|>|H|$; for equal sizes the entry can be nonzero only for conjugate subgroups, on the diagonal. There the condition in the numerator says the representative belongs to the normalizer $N_G(H)=\{g:gHg^{-1}=H\}$, so the diagonal entry is the positive integer $[N_G(H):H]$. A triangular matrix with these entries is invertible over $\mathbb Q$ and injective on the integer lattice. The map already preserves addition and multiplication. $\square$

## 61.3 Multiply once in the permutation group on three letters

Take $G=S_3$, with subgroup conjugacy representatives $1,C_2,C_3,G$. Use the columns $R=[G/1]$, $X=[G/C_2]$, $Y=[G/C_3]$, and $\mathbf 1=[G/G]$ in order, and the subgroups in the same order for rows. Formula (61.3) gives
$$
 \begin{pmatrix}
 6&3&2&1\\
 0&1&0&1\\
 0&0&2&1\\
 0&0&0&1
 \end{pmatrix}.
\tag{61.5}
$$
The first row records set sizes. The subgroup of order two is self-normalizing, so it fixes one point of $X$. The subgroup of order three is normal, so it fixes both points of $Y$. To compute $X^2$, square each coordinate of the column for $X$, obtaining $(9,1,0,0)$, exactly the column of $R+X$. In terms of pairs, the diagonal forms a three-point orbit, and the six ordered pairs of distinct points form a free orbit. This is neither squaring orbit coefficients nor using the size alone.

Given only candidate marks $(a,b,c,d)$, solve (61.5) from the bottom row up to obtain the orbit coefficients
$$
 n_{\mathbf 1}=d,\qquad n_Y=(c-d)/2,\qquad
 n_X=b-d,\qquad n_R=(a-3b-c+3d)/6.
\tag{61.6}
$$
Integer candidate coordinates need not give integer orbit coefficients, and even if those coefficients are all integers, some can be negative. The [next chapter](62_mobius_inversion_and_burnside_idempotents.md) uses subgroup containment to give the integral criterion for general finite groups.

## Exercises

[See the solutions](SOLUTIONS.md#chapter-61)

<div data-mb-exercise="ct-61-1">

**Exercise 61.1.** Let $G=C_p$, with prime $p$. Write the mark columns of the free orbit and the unit, compute the square of the free orbit, and give the condition on two integer coordinates to be in the image.

</div>

<div data-mb-exercise="ct-61-2">

**Exercise 61.2.** For $G=C_2$, compare a free two-point set and a set of two globally fixed points. Show that their action groupoids have equal cardinality but that their actions are not isomorphic.

</div>

<div data-mb-exercise="ct-61-3">

**Exercise 61.3.** Use stabilizers to prove $XY=R$ and $Y^2=2Y$ for (61.5), then check by marks coordinate by coordinate.

</div>

<div data-mb-exercise="ct-61-4">

**Exercise 61.4.** Decide whether $(6,2,6,0)$ is the mark vector of a virtual class, a genuine finite action, or neither.

</div>

<div data-mb-exercise="ct-61-5">

**Exercise 61.5.** Let $H=C_2\le S_3$. Explain how to read the marks after restricting a $G$-set to an $H$-set. Restrict $X,Y$ from (61.5).

</div>
