# Chapter 82 — Adjacent Edges Give a Route: What Do Triangles and Tetrahedra Add?

A string of composable arrows in an ordinary category determines the composite across every longer segment. In the nerve these longer edges sit inside face restrictions. A triangle encodes one composition, and a tetrahedron equates two orders of triple composition. Thus a small number of low-dimensional checks can recognize data that actually come from an ordinary category rather than freely specified boundaries.

## 82.1 Why an Ordinary Nerve Reads Only Through Degree Two

For a small category $\mathcal C$, write $N\mathcal C$ for its nerve, whose $m$-simplices are functors $[m]\to\mathcal C$. Here $[m]$ is the category of the finite linear order, with one arrow for each $i\le j$. A functor is equivalent to a string of $m$ composable edges; every nonadjacent arrow is forced by composition. More explicitly, choose objects $x_i$ at each position $i$ and arrows $f_{ij}:x_i\to x_j$ for $i<j$, subject to
$$
f_{ik}=f_{jk}f_{ij}\qquad(0\le i<j<k\le m).
$$
Composition is written with the right-hand map acting first. Equal indices give identities.

**Proposition 82.1.** The nerve $N\mathcal C$ is $2$-coskeletal. A lower table can be completed to a nerve simplex exactly when its triangles give the displayed composition relations.

**Proof.** At truncation degree two, a map $T_2\Delta[m]\to T_2N\mathcal C$ supplies an object per vertex, an edge for each ordered pair of distinct positions, and a triangle for each ordered triple of distinct positions. The triangles impose the displayed relation, while maps repeating two or three positions factor through lower degrees and have forced degenerate data. A triangle of $N\mathcal C$ is a composable pair together with its composite, so the relations suffice to define a unique functor $[m]\to\mathcal C$ from the prescribed objects and arrows. Its restrictions give the original table on each low-degree map because all vertices, edges, and triangles agree. Thus the unit is bijective in each dimension $m$. $\square$

It is not generally one-coskeletal. For example, with one object and some nonidentity endomorphism $h$, prescribe a one-truncated triangle whose endpoints all agree and whose edges are $f_{01}=f_{12}=\mathrm{id}$, $f_{02}=h$. This gives a two-simplex of the one-coskeleton but cannot be a triangle of the nerve.

## 82.2 Unique Triangles Compose, and Three Consecutive Edges Test Associativity

For a simplicial set $X$, use $d_1,d_0$ as source and target of edges. Reading each adjacent edge of an $X_m$ simplex gives the map
$$
S_m:X_m\to X_1\times_{X_0}\cdots\times_{X_0}X_1 .
$$
The right side has $m$ copies of $X_1$. Each preceding target is fixed to equal the next source, not left as an arbitrary product of edges.

**Theorem 82.1 (Reconstruction from low degrees).** Suppose $X$ is $2$-coskeletal, $S_2$ is bijective, and $S_3$ is surjective. Then $X$ is isomorphic to the nerve of a small ordinary category. Conversely an ordinary nerve is $2$-coskeletal and every $S_m$ is bijective.

**Proof.** The converse follows from the description by composable strings and Proposition 82.1. For the forward direction use $X_0$ as objects, $X_1$ as arrows, and $s_0(x)$ as the identity of $x$. For a composable pair $f:x\to y$ and $g:y\to z$, the bijection $S_2$ supplies a unique triangle. Define $gf$ to be its edge at $02$, the value of the middle face $d_1$. The two degeneracies $s_0(f),s_1(f)$ of the edge $f$ repeat its source and target respectively. Their adjacent edges are respectively $\mathrm{id}_x,f$ and $f,\mathrm{id}_y$, while the long edge is $f$ in both cases. This gives the two unit laws.

Given three composable edges $f,g,h$, surjectivity of $S_3$ supplies a tetrahedron. Its faces $012$ and $123$ give $gf$ and $hg$, respectively. The face $013$ reads the long edge $03$ as $(hg)f$, while face $023$ reads that same $03$ as $h(gf)$. They coincide, proving associativity. Only existence of a tetrahedron was needed, not a separate hypothesis of uniqueness.

Call the resulting category $\mathcal C$. Its nerve and $X$ have naturally isomorphic truncations through degree two: the objects and edges agree, $S_2$ identifies the triangles by adjacent edges, the long edges correspond by the definition of composition, and the degeneracies by the identities. Both simplicial sets are $2$-coskeletal, so the right adjoint of Chapter 81 recovers the full isomorphism from the truncated one. $\square$

Under these precise assumptions, every higher adjacent-edge map is therefore also a bijection. Higher degrees require no second set of composition rules. See also [Lurie's account of ordinary nerves in Kerodon §1.3.1](https://kerodon.net/tag/002M).

## 82.3 Exercises

<div data-mb-exercise="ct-82-1">

**82.1** In the category $[2]$, take adjacent edges $0\to1\to2$. Why can an identity not be chosen as the third edge of a nerve triangle? Which third edge is allowed?

</div>

<div data-mb-exercise="ct-82-2">

**82.2** In a category with one object and a nonidentity endomorphism $h$, write a triple of edges present in the one-coskeleton but absent in the nerve. Why is checking endpoints insufficient?

</div>

<div data-mb-exercise="ct-82-3">

**82.3** In the reconstruction of Theorem 82.1, read one unit law from $s_0(f)$ and the other from $s_1(f)$. Identify which endpoint is repeated in each case.

</div>

<div data-mb-exercise="ct-82-4">

**82.4** Given a tetrahedron with adjacent edges $f,g,h$, spell out how to read $02$, $13$, and $03$. Why do the two calculations of $03$ refer to the same long edge and not to different ones?

</div>

<div data-mb-exercise="ct-82-5">

**82.5** For ordinary small categories $\mathcal C,\mathcal D$, let $N\mathcal C\to N\mathcal D$ be a simplicial map. Show that it comes from a unique functor $\mathcal C\to\mathcal D$.

</div>
