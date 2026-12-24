# Chapter 73 — Splitting an Object along a Disjoint Sum

A function into a disjoint union of two sets divides its domain into two parts, according to which side it lands in. The coproduct symbol alone does not guarantee this behavior. After gluing two pieces, pulling back should recover those pieces without creating overlap across the two sides. This chapter expresses those requirements using slice categories and gives an example where product distributivity survives but decomposition fails.

## 73.1 Giving the Two Sides or Giving the Whole Object

Suppose $\mathcal C$ has finite coproducts and pullbacks. Fix objects $A,B$, with coproduct injections $i_A:A\to A+B$ and $i_B:B\to A+B$. In the slice $\mathcal C/A$, an object is an arrow $X\to A$, and a morphism is an arrow respecting the maps to $A$. Write
$$
\Sigma_{A,B}:(\mathcal C/A)\times(\mathcal C/B)\longrightarrow\mathcal C/(A+B).
$$
It sends a pair $x:X\to A$, $y:Y\to B$ to $x+y:X+Y\to A+B$. In the other direction, $\Delta_{A,B}$ sends $p:Z\to A+B$ to the two pullbacks
$$
Z_A=Z\times_{A+B}A,\qquad Z_B=Z\times_{A+B}B.
$$
Here $p$ is held fixed. The subscript specifies which side to pull back along; exchanging $A$ and $B$ generally changes the object.

**Proposition 73.1.** There is an adjunction $\Sigma_{A,B}\dashv\Delta_{A,B}$.

**Proof.** An arrow $X+Y\to Z$ in the slice is equivalent to arrows $X\to Z$ and $Y\to Z$ whose composites to $A+B$ are $i_Ax$ and $i_By$, respectively. By the pullback universal property, this is exactly a pair of arrows $X\to Z_A$ over $A$ and $Y\to Z_B$ over $B$. Restriction and the universal properties give the two correspondences, naturally in both slice variables. $\square$

The counit is the map $Z_A+Z_B\to Z$ induced by the pullback projections. The unit sends the original $X,Y$ into the two sides obtained by gluing and pulling back again. If these maps are isomorphisms, neither splitting and reassembling nor reassembling and splitting loses information.

## 73.2 A Criterion: Empty Objects, Same-Side Pullbacks, and Cross-Side Intersection

Call $\mathcal C$ **finitely extensive** if $\mathcal C/0$ is equivalent to the terminal category and $\Sigma_{A,B}$ is an equivalence for every $A,B$. The empty coproduct condition says exactly that the initial object is strict: every arrow $T\to0$ is an isomorphism. Indeed, if that arrow is isomorphic to $0\to0$ in the slice, its underlying arrow is an isomorphism; conversely, strictness makes every slice object isomorphic to this terminal object.

**Theorem 73.2 (Testing finite extensivity).** The category $\mathcal C$ is finitely extensive if and only if the following conditions all hold:

1. The initial object $0$ is strict.
2. The coproduct injections are monomorphisms, and $A\times_{A+B}B\cong0$.
3. For each $p:Z\to A+B$, the canonical map $Z_A+Z_B\to Z$ is an isomorphism.

**Proof.** Under finite extensivity the unit and counit of the adjunction are isomorphisms, so condition 3 holds. The pair $(A\xrightarrow{\mathrm{id}}A,\;0\to B)$ assembles to $i_A$. The first component of the unit is the diagonal $A\to A\times_{A+B}A$, which is an isomorphism exactly when $i_A$ is monic. The second is $0\to A\times_{A+B}B$, giving disjointness. Interchanging $A,B$ gives the other monomorphism. Condition 1 is the empty coproduct requirement.

Conversely, condition 3 makes the counit an isomorphism. For the pair $(x:X\to A,\ y:Y\to B)$, map $X+Y$ to $A+B$. Put $U=(X+Y)\times_{A+B}A$ and apply condition 3 to $U\to X+Y$ to split $U$ along $X,Y$. Its $X$ part is $X\times_{A+B}A\cong X$ because $X\to A+B$ factors through the monomorphism $i_A$. Its $Y$ part is $Y\times_{A+B}A\cong Y\times_B0\cong0$, first by disjointness and then by strictness (the pullback has an arrow to $0$). Thus $U\cong X$, with the canonical arrow $X\to U$ an isomorphism. The other side is symmetric. The unit is an isomorphism as well, so the adjunction is the required equivalence. $\square$

Condition 3 preserves the entire decomposition under arbitrary pullback, not merely the identification of two disjoint subobjects. Condition 2 prevents the two sides of a single representation from supplying duplicate data.

## 73.3 Distributivity Is a Consequence, Not a Definition

In a finitely extensive category, take the second projection $p:W\times(A+B)\to A+B$. Its two pullbacks are $W\times A$ and $W\times B$; the counit is
$$
(W\times A)+(W\times B)\ \xrightarrow{\ \cong\ }\ W\times(A+B).
$$
Thus products distribute over finite coproducts (the empty case also follows from strictness). Distributivity alone does not suffice. In the two-element chain $0<1$ as a thin category, product is minimum and coproduct is maximum, so the distributive law holds. For $A=B=1$, both injections are $\mathrm{id}_1$ and their pullback is still $1$, not $0$. The data from the two sides already coincides before any splitting.

## 73.4 Reading the Criterion in Sets and Topological Spaces

In $\mathbf{Set}$, the empty set is initial, coproduct injections are tagged injections, and their intersection is empty. For any function $p:Z\to A+B$, the domain splits into the inverse images $Z_A,Z_B$, whose tagged sum maps bijectively to $Z$. In $\mathbf{Top}$, use the topological disjoint union. Its two summands are clopen, so their inverse images are clopen in $Z$ as well. The canonical arrow is more than a bijection: a subset is open exactly when its restrictions to both pieces are open. The same two pieces recover the topology. The next chapter treats gluing with a nonempty overlap, when one of the attaching maps is injective.

## 73.5 Exercises

<div data-mb-exercise="ct-73-1">

**73.1** Let $A=\{a\},B=\{b\}$. Suppose $p:\{0,1,2\}\to A+B$ sends $0,2$ to the left and $1$ to the right. Write $\Delta_{A,B}(p)$ and the action of the counit. What changes if the right side has empty inverse image?

</div>

<div data-mb-exercise="ct-73-2">

**73.2** For topological spaces, prove continuity of the inverse of $Z_A+Z_B\to Z$ for $p:Z\to A+B$. Give an example where the analogous claim fails for an infinite partition by pairwise disjoint closed subspaces.

</div>

<div data-mb-exercise="ct-73-3">

**73.3** Regard a lattice as a thin category. Explain why an element $A\ne0$ prevents it from being finitely extensive. Explain why distributivity of products over coproducts still holds in a nontrivial distributive lattice.

</div>

<div data-mb-exercise="ct-73-4">

**73.4** In a finitely extensive category, prove that if $m:X\to A$ and $n:Y\to B$ are monomorphisms, so is $m+n:X+Y\to A+B$. Explain why monomorphisms in slices agree with monomorphisms of underlying arrows.

</div>

<div data-mb-exercise="ct-73-5">

**73.5** Let $\mathcal C$ be finitely extensive. Prove that the slice $\mathcal C/T$ is finitely extensive for each fixed object $T$. Identify the category in which to construct the initial object, coproducts, and pullbacks.

</div>
