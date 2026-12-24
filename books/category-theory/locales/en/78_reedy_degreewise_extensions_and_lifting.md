# Chapter 78 — Extending a Diagram by Choosing a Filler at Each Degree

Suppose we already know the objects and arrows in lower degrees. Must we separately choose maps for every new arrow? The preceding chapter packages incoming and outgoing data and determines their composite from the lower diagram. We can choose an intermediate object and then use unique down-then-up factorization to assemble the remaining arrows. The same principle extends a natural filler between diagrams, using relative incoming data and relative boundary constraints.

## 78.1 Extending by Degree Factors the Lower Comparison

Fix $\mathcal R$ and $n\in\mathbb N$. Write $\mathcal R_{<n}$ for the full subcategory on degrees below $n$ and $\mathcal R_{\le n}$ for the analogous inclusive one. Suppose $X:\mathcal R_{<n}\to\mathcal C$ is given, and each object $r$ of degree $n$ has the required $L_rX,M_rX$.

**Theorem 78.1 (Extension by degree).** Extending $X$ to $\mathcal R_{\le n}$ amounts to a separate choice of factorization at each object $r$ of degree exactly $n$,
$$
L_rX\longrightarrow X_r\longrightarrow M_rX
$$
with composite $\gamma_r$. Arrows between distinct objects in the same degree require no additional choices.

**Proof.** Any extension gives these factorizations. Conversely, use the colimit injections and the left factor to define each nonidentity direct input. Use the right factor and the limit projections for each nonidentity inverse output. Keep the lower diagram and assign identities as usual. Composites between direct arrows or between inverse arrows are respected by the cocone or cone conditions. For each remaining arrow, use its Reedy factorization $f=f^+f^-$.

It remains to check composition. For $f,g$ composable at an object $r$, refactor the middle piece $g^-f^+$ as $h^+h^-$. If the common object has degree below $n$, the two middle arrows are lower-degree maps and the old functor respects this equality. If it has degree $n$ and either middle arrow is an identity, the equality is immediate. Otherwise $f^+$ strictly ascends to degree $n$ and $g^-$ strictly descends from it, so both endpoints and the intermediate object of $h^+h^-$ have degree below $n$. In this case the chosen factorization has composite $\gamma_r$, exactly requiring that composing the assigned direct input and inverse output agrees with the old value of the lower arrow. After this replacement, the outer factors compose within their respective direct and inverse subcategories. They give the unique Reedy factorization of $gf$, so the assigned maps form a functor. These cases exhaust the needed composition conditions. $\square$

For example, in degree one of $\Delta^{\mathrm{op}}$, a vertex set determines the diagonal $X_0\to X_0\times X_0$. Choosing edges factors this map: choose a specified degenerate loop at each vertex, then give each edge an ordered pair of endpoints. The diagonal says the degenerate edge has both endpoints at its given vertex. There can be several edges over a single pair, or no edge over some pairs.

## 78.2 Filling a Square of Diagrams by Degree

Consider a commutative square of diagrams
$$
\begin{array}{ccc}
A&\xrightarrow{u}& X\\
\downarrow i&&\downarrow p\\
B&\xrightarrow{v}&Y .
\end{array}
$$
Suppose we have chosen a filler $\ell:B\to X$ in degrees below $n$, with $\ell i=u$ and $p\ell=v$. Fix an object $r$ of degree $n$ and assume the latching and matching objects and the following pushout and pullback exist:
$$
E_r=A_r\sqcup_{L_rA}L_rB,\qquad
G_r=Y_r\times_{M_rY}M_rX .
$$
The object $E_r$ joins the specified part $A_r$ to the inputs from lower levels of $B$. The object $G_r$ combines the prescribed image in $Y_r$ with a compatible boundary in lower levels of $X$, requiring agreement in $M_rY$.

**Theorem 78.2 (Relative lifting).** The lower filler extends to degree $n$ exactly if for every object $r$ of degree $n$ the following square has a diagonal $B_r\to X_r$:
$$
\begin{array}{ccc}
E_r&\longrightarrow&X_r\\
\downarrow&&\downarrow\\
B_r&\longrightarrow&G_r .
\end{array}
$$

**Proof.** The left map is assembled from $i_r$ and the latching map of $B$. The top is assembled from $u_r$ and the map $L_rB\to L_rX\to X_r$ obtained from the lower filler. The two input maps agree on $L_rA$, by $\ell i=u$ on the lower direct inputs and naturality of $u$. The right map uses $p_r$ and the matching projection for $X$. The bottom uses $v_r$ and the map $B_r\to M_rB\to M_rX$ from the lower filler. Agreement in $M_rY$ follows from $p\ell=v$ below and naturality of $v$. To compare the two paths on the $A_r$ input, projection to $Y_r$ uses the original square and projection to $M_rX$ uses naturality of $u$ and lower $\ell i=u$. On the $L_rB$ input, projection to $Y_r$ uses naturality of $p,v$ and lower $p\ell=v$, whereas projection to $M_rX$ uses naturality of the lower comparison $\gamma_r$ with respect to $\ell$. These four equalities give commutativity of the new square.

Compatibility of a diagonal with the top means agreement on $A_r$ and naturality with each direct input. Compatibility on the bottom and right enforces the assigned map into $Y_r$ and naturality with each inverse output. Reedy factorization then gives naturality for all remaining arrows. Conversely, a natural extension satisfies these same equalities for the direct and inverse arrows, so gives such a diagonal. Choices for different $r$ use the same lower filler and add no equations between choices at this degree. $\square$

This is a local criterion that can be applied repeatedly when the required limits and colimits exist. If all such local squares admit fillers at every degree, recursion gives a filler of the full diagrams, choosing the needed diagonals at each degree. The criterion does not assert that these relative maps have lifts in an arbitrary category.

## 78.3 Exercises

<div data-mb-exercise="ct-78-1">

**78.1** For $X_0=\{a,b\}$, give a degree-one extension with one edge $a\to b$ besides the degenerate loops. Write the two maps of the factorization and check their composite.

</div>

<div data-mb-exercise="ct-78-2">

**78.2** Fix a set $S=X_0$ with at least two elements. Compare the extensions with $X_1=S$ (only degenerate edges) and $X_1=S\times S$ (one edge over each ordered pair). Why are they not isomorphic with the vertices fixed?

</div>

<div data-mb-exercise="ct-78-3">

**78.3** Let the indexing category have only the direct arrow $0\to1$ besides identities, with degrees given by the labels. In a category with initial and terminal objects, compute $E_1,G_1$ at degree one and interpret the diagonal conditions.

</div>

<div data-mb-exercise="ct-78-4">

**78.4** Instead take the unique nonidentity arrow to be the inverse arrow $1\to0$, with the same degrees. Compute $E_1,G_1$ and identify which side now records naturality.

</div>

<div data-mb-exercise="ct-78-5">

**78.5** For degree one with $X_0=\{a,b\}$, try assigning the specified degenerate edge of $a$ the endpoint pair $(b,b)$. Which required equality fails? Why cannot adding other edges repair this assigned value?

</div>
