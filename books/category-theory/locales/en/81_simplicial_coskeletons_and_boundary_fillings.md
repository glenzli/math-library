# Chapter 81 — How Much Higher Data Can Be Filled from Low-Degree Boundaries?

The skeleton generates the smallest data that must be retained from low degrees. The coskeleton asks the reverse question: if only the low degrees are specified, can every compatible low-degree pattern be regarded as one higher simplex? This construction can add simplices that the original set did not have. It can also identify original simplices when their observed lower restrictions agree. One right adjoint explains both possibilities.

## 81.1 All Lower Restrictions as a Natural Transformation

Fix $n\ge0$. Write $\Delta_{\le n}$ for the full subcategory on $[0],\ldots,[n]$, and let the truncation functor $T_n$ restrict a simplicial set to $\Delta_{\le n}^{\mathrm{op}}$. For a truncated diagram $A:\Delta_{\le n}^{\mathrm{op}}\to\mathbf{Set}$, set
$$
(C_nA)_m=\operatorname{Nat}(T_n\Delta[m],A).
$$
An element assigns an element of $A_p$ to every $p\le n$ and every monotone map $\alpha:[p]\to[m]$, with compatibility under all lower operations. Nonsurjective and degenerate maps must be included; the pattern is not a list of unrelated faces. For $\theta:[k]\to[m]$, postcomposition gives $\Delta[k]\to\Delta[m]$ and hence $T_n\Delta[k]\to T_n\Delta[m]$. Precomposing natural transformations defines $(C_nA)_m\to(C_nA)_k$, giving a simplicial set by functoriality.

**Proposition 81.1 (Right adjoint to truncation).** There is a natural bijection
$$
\operatorname{Hom}_{\mathbf{sSet}}(X,C_nA)
\cong\operatorname{Nat}(T_nX,A).
$$
Moreover $T_nC_nA\cong A$, so $C_n$ is fully faithful.

**Proof.** Given $\phi:T_nX\to A$, regard any simplex $x\in X_m$ as the Yoneda map $\bar x:\Delta[m]\to X$ and assign it the image $\phi\,T_n\bar x$. Simplicial operations on Yoneda maps are precomposition, so this defines $X\to C_nA$. Conversely, take a given map's lower components. For $m\le n$, fullness means $T_n\Delta[m]$ is the representable at $[m]$ in the truncated category. Evaluation on $\mathrm{id}_{[m]}$ identifies $(C_nA)_m\cong A_m$. Convert the lower components by this evaluation to obtain $\phi$. The constructions are inverse: the original truncated diagram is recovered by evaluation; in the other direction the value of the image of $x$ at a lower map $\alpha$ must, by naturality, be obtained from $X(\alpha)x$ using the corresponding lower component. Both constructions therefore give the same table. The lower evaluation is natural in $A$, so the adjunction's counit is invertible, proving full faithfulness. $\square$

Write $\operatorname{cosk}_nX=C_nT_nX$. The natural unit $X\to\operatorname{cosk}_nX$ sends a simplex to its entire table of lower restrictions. If this unit is invertible, call $X$ **$n$-coskeletal**.

## 81.2 Two Direct Low-Degree Calculations

When $n=0$, the maps merely select positions, so
$$
(C_0A)_m=A_0^{m+1}.
$$
Every ordered vertex list gives one simplex, and an operator selects or repeats coordinates according to the corresponding monotone map. Even if the old graph lacked any edges between distinct vertices, its zero-coskeleton inserts one directed edge for every pair of vertices.

When $n=1$, specify the $m+1$ vertices and one edge on each ordered pair of indices $i<j$. Writing the vertices as $v_i$ and the edges as $e_{ij}$, compatibility is $d_1e_{ij}=v_i$ and $d_0e_{ij}=v_j$. A map whose two endpoint positions coincide does not select a free edge: as a lower operator, it forces $s_0v_i$. Thus the one-coskeleton does not yet require two composable edges and a third edge to satisfy a composition law. That constraint needs two-simplices.

## 81.3 Above the Truncation, Boundaries Have Unique Fillers

**Theorem 81.1 (Boundary criterion).** A simplicial set $X$ is $n$-coskeletal exactly if for every $m>n$, the boundary restriction
$$
X_m\longrightarrow\operatorname{Hom}_{\mathbf{sSet}}(\partial\Delta[m],X)
$$
is bijective.

**Proof.** For $m>n$, no monotone map from the retained lower degrees can surject onto $[m]$. Thus $T_n\partial\Delta[m]=T_n\Delta[m]$. If $X$ is coskeletal, Proposition 81.1 identifies the two mapping sets with maps from this same truncation, so restriction is bijective.

Conversely put $Y=\operatorname{cosk}_nX$. The unit is already bijective in lower degrees. The invertible counit makes $Y$ an $n$-coskeleton, and by the direction proved above $Y$ has unique fillers for higher boundaries. Induct on $m>n$, supposing the unit is an isomorphism in all degrees below $m$. Every simplex of $\partial\Delta[m]$ factors through a proper face, so that subset is generated below degree $m$. Proposition 80.2, applied to its degree-$m-1$ skeleton, shows the unit induces a bijection on boundary maps. The two sets $X_m,Y_m$ both map bijectively to their respective boundary maps, and these bijections commute with the unit. Thus the unit is bijective in degree $m$ too. Induction gives a simplicial isomorphism. $\square$

## 81.4 Exercises

<div data-mb-exercise="ct-81-1">

**81.1** If $A_0=\{a,b\}$, count the elements of $(C_0A)_m$ and compute the edge of $(a,b,a)$ selected by $[1]\to[2]$ at vertices $0,2$.

</div>

<div data-mb-exercise="ct-81-2">

**81.2** Take a one-truncated set with vertices $a,b$, one degenerate loop at each, and one additional edge $a\to b$. List the vertex triples of all two-simplices in its one-coskeleton and explain how endpoint conditions restrict the list.

</div>

<div data-mb-exercise="ct-81-3">

**81.3** For $n=1,m=2$, compare $T_1\partial\Delta[2]$ and $T_1\Delta[2]$ directly. Why is the identity in degree two not visible in the lower table?

</div>

<div data-mb-exercise="ct-81-4">

**81.4** Prove $\operatorname{cosk}_1\partial\Delta[2]\cong\Delta[2]$. Identify the natural simplex absent from the old boundary but inserted by completion.

</div>

<div data-mb-exercise="ct-81-5">

**81.5** Let $X$ be the nerve of a category with two objects and only identity arrows. Which edges are inserted by the zero-coskeleton? Is the unit bijective in degree one?

</div>
