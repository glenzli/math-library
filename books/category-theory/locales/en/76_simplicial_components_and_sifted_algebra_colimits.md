# Chapter 76 — Reading Simplicial Components from Edges and Assembling Algebra Operations

A simplicial set is a diagram in infinitely many degrees, but its colimit in sets, recording connected components, uses only vertices and edges. Degenerate edges provide the common section used in the previous chapter. The same idea explains a practical use of sifted colimits for algebras: assemble the underlying sets first, then represent all finitely many inputs at a common stage so that equations still pass to the result.

## 76.1 The Set Colimit of a Simplicial Set Reads Only Endpoints

Let $\Delta$ be the category of finite nonempty linear orders $[n]=\{0,\ldots,n\}$ and order-preserving maps. A simplicial set is $X:\Delta^{\mathrm{op}}\to\mathbf{Set}$, with $X_n=X([n])$. The face maps $d_0,d_1:X_1\rightrightarrows X_0$ give the endpoints of an edge, and the degeneracy $s_0:X_0\to X_1$ satisfies $d_0s_0=d_1s_0=\mathrm{id}_{X_0}$.

**Proposition 76.1 (Vertex components).** There is a natural isomorphism
$$
\operatorname{colim}_{\Delta^{\mathrm{op}}}X\ \cong\
\operatorname{coeq}(d_0,d_1:X_1\rightrightarrows X_0).
$$

**Proof.** Write $Q$ for the quotient on the right. Fix $n$ and a simplex $x\in X_n$. For each $0\le i\le n$, let $v_i:[0]\to[n]$ select vertex $i$. For two vertices, say $i\le j$, the map $[1]\to[n]$ selecting the ordered endpoints $i,j$ gives an edge whose ends are $X(v_i)(x),X(v_j)(x)$, identified in $Q$. Send $x$ to the quotient class of any vertex, independently of this choice. For $\alpha:[m]\to[n]$, vertex $i$ of $X(\alpha)(x)$ is vertex $\alpha(i)$ of $x$. The maps therefore form a cocone.

Conversely, the map at $X_0$ of any cocone must identify the endpoints of each edge, so it factors uniquely through $Q$. Each higher-degree component is determined by the projection along any vertex and hence comes from this factorization. This is the required universal property. $\square$

The right side is a reflexive coequalizer, which commutes with finite products by the previous chapter. Since simplicial products are degreewise, the result also applies to products, so $\Delta^{\mathrm{op}}$ is sifted. It is not filtered: take the distinct opposite arrows from $[1]$ to $[0]$ corresponding to maps in $\Delta$ choosing vertices $0,1$. Any further composition with an arrow from $[0]$ to some $[n]$ gives, in $\Delta$, two distinct constant maps $[n]\to[1]$. The convention to use nonempty linear orders matters here.

## 76.2 Finitely Many Inputs Can Be Evaluated at a Common Stage

Let $\mathbb T$ be a single-sorted finitary equational theory. Each operation has finite arity, including nullary constants. Given a sifted small category $\mathcal I$ and a diagram $A:\mathcal I\to\mathbb T\text{-}\mathbf{Alg}$, let $U$ be the underlying-set functor. Put $C=\operatorname{colim}_{i\in\mathcal I}U(A_i)$ with structure maps $\iota_i$.

**Theorem 76.2 (Underlying sets create sifted colimits).** There is a unique $\mathbb T$-algebra structure on $C$ making every $\iota_i$ a homomorphism. These maps exhibit the colimit in the algebra category.

**Proof.** Fix a $k$-ary operation $\omega$. The stage operations commute with the diagram homomorphisms and therefore induce a map of colimits. Define the operation using the sifted comparison isomorphism:
$$
C^k\ \cong\ \operatorname{colim}_{i\in\mathcal I}U(A_i)^k
\xrightarrow{\ \operatorname{colim}\omega_i\ } C.
$$
The first arrow uses the comparison inverse: a $k$-tuple whose entries might have been given in different stages is represented by one tuple at a common stage. Because diagram arrows respect the operation, the result does not depend on the representative. The nullary comparison is also an isomorphism, so constants are defined. By construction each $\iota_i$ respects operations, and every $k$-tuple is represented at a stage, so these requirements determine the operations uniquely.

Fix any equation and any assignment to all its variables. There are only finitely many distinct variables in this equation, so the same comparison lifts them simultaneously to some $A_i$, preserving repeated occurrences of any variable. The equation holds in $A_i$, and the homomorphism into $C$ transfers it to the original assignment. Finally, a cocone of homomorphisms to any algebra $B$ gives a unique map $C\to U(B)$ by the set colimit. Checking operations on common-stage representatives shows this map is a homomorphism. The colimit is therefore created as stated. $\square$

The proof requires finite operation arities, not a finite list of axioms. Each axiom is checked on its own. Infinitary operations would require the corresponding product comparisons; siftedness alone does not provide them. In the case of a reflexive coequalizer, an immediate consequence is that the set quotient by the two arrows already gives a relation compatible with every finitary operation.

## 76.3 Exercises

<div data-mb-exercise="ct-76-1">

**76.1** Compute the set colimits of the constant simplicial set $S$ and of the standard simplex $\Delta[n]$. In the latter case, explain how an edge identifies any two distinct vertices.

</div>

<div data-mb-exercise="ct-76-2">

**76.2** Adjoin the empty linear order $[-1]$ to $\Delta$. What kind of object is it in the opposite category? Identify the stage at which the set colimit of an extended diagram is read, and explain why this is not the same definition as the vertex components before augmentation.

</div>

<div data-mb-exercise="ct-76-3">

**76.3** Given simplicial sets $X,Y$, prove directly using degenerate edges that the component of $(x,y)$ is uniquely determined by the separate components of $x,y$, where $x\in X_0,y\in Y_0$. Do not use the general product-colimit theorem.

</div>

<div data-mb-exercise="ct-76-4">

**76.4** Let $B$ be the free monoid on $a,b$ and $A$ the free monoid on $a,b,c$. The homomorphisms $d_0,d_1:A\rightrightarrows B$ fix $a,b$ and send $c$ to $a,b$, respectively. Give a common section and compute the monoid coequalizer from the underlying word classes.

</div>

<div data-mb-exercise="ct-76-5">

**76.5** For monoids, explain why the proof of Theorem 76.2 must include nullary operations. Compare the set colimit of an empty diagram with the underlying set of its colimit as a diagram of monoids.

</div>
