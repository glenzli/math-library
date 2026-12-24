# Chapter 85 — Why the Two Ends of an Arrow Deliberately Move in Opposite Directions

Often we ask not only how one object maps into another, but how an existing arrow changes as its source and target change. In the ordinary arrow category the two endpoints move in the same direction. The Hom functor, however, is contravariant in the source and covariant in the target. The twisted arrow category records precisely these two motions as its morphisms. It provides both a typed indexing category for arrows and a description of a special subdivision of the simplicial nerve. This chapter connects the descriptions and computes explicit examples for finite chains and groups, preparing the ordinary limit construction of ends in the next chapter.

Prerequisites: [Ordinary Nerves and the Segal Reconstruction](82_ordinary_nerves_and_segal_reconstruction.md), [Chapter 1](01_categories_functors_natural_transformations.md).

## 85.1 Precomposing and postcomposing outward

Fix a small category $C$. The twisted arrow category $\operatorname{Tw}(C)$ has the arrows $f:x\to y$ of $C$ as objects. A morphism from $f:x\to y$ to $g:x'\to y'$ is an ordered pair
$$
(u:x'\to x,\ v:y\to y'),\qquad g=vfu.
$$
Products are written with the rightmost factor acting first. The identity is $(1_x,1_y)$. If the next morphism is $(u':x''\to x',v':y'\to y'')$, the composite is $(uu',v'v)$, because $(v'v)f(uu')=v'(vfu)u'$. Composition stays within the specified morphisms, and identities and associativity come from $C$. The source-side arrow has the reverse direction from an ordinary commuting square.

**Proposition 85.1 (category of elements).** The projection $\pi:\operatorname{Tw}(C)\to C^{\mathrm{op}}\times C$ sends $f:x\to y$ to $(x,y)$ and $(u,v)$ to $(u^{\mathrm{op}},v)$; it is the projection of the category of elements of the Hom functor. In particular, given a fixed object $f$ and an outgoing base arrow $(u^{\mathrm{op}},v)$, there is a unique lift with source $f$.

**Proof.** The source of the base arrow is $(x,y)$, so the target of $u$ is $x$ and the source of $v$ is $y$. The Hom functor sends $f$ to $vfu$, which is the target object of the lift in the category of elements. Its only possible morphism is the prescribed pair $(u,v)$, which indeed satisfies the definition. Compatibility with composition follows from the preceding formula. $\square$

Each fiber therefore consists of the arrows of $C(x,y)$ and only their identity morphisms. This is the discrete opfibration property for ordinary categories; reversing the twisted arrow category changes the direction of the projection and the conventions must not be mixed.

## 85.2 Two directly computable models: orders and groups

Regard a poset as a category with exactly one arrow for each comparable pair. Objects then correspond to interval endpoints $(i,j)$ with $i\le j$. A morphism from $(i,j)$ to $(k,l)$ exists precisely when $k\le i\le j\le l$. It is unique, so the twisted arrow category is the inclusion poset of nonempty closed intervals. The chain $[n]=\{0,\ldots,n\}$ consequently has $(n+1)(n+2)/2$ twisted arrow objects.

For the one-object category of a group $G$, every group element is a twisted arrow object. A twisted arrow morphism from $f$ to $g$ is given by $(u,v)\in G\times G$ subject to $g=vfu$. For any choice of $u\in G$, there is exactly one possible $v=gu^{-1}f^{-1}$. These morphisms are invertible, because both components are invertible. The twisted arrow category is a connected groupoid. An automorphism of a fixed object is determined by $u$, and the first component multiplies in reverse composition order, so its automorphism group is isomorphic to $G^{\mathrm{op}}$, also isomorphic to $G$ by inversion. Counting only the available objects and ignoring the direction of $u$ would lose this automorphism data.

## 85.3 Edgewise subdivision of the nerve

Define a functor $e$ on the simplex category $\Delta$. It sends $[n]$ to the ordered join $[n]^{\mathrm{op}}\star[n]$: first the reversed-index block, then the forward-index block, with a total of $2n+2$ positions. Identify it with $[2n+1]$ in its usual numbering. For a monotone map $\theta:[m]\to[n]$, the induced map on the two blocks is
$$
e(\theta)(i)=
\begin{cases}
n-\theta(m-i),&0\le i\le m,\\
n+1+\theta(i-m-1),&m+1\le i\le 2m+1.
\end{cases}
$$
Each part is monotone, the first taking values at most $n$ and the second at least $n+1$, hence the combined map is monotone. Following indices within the two blocks gives preservation of identities and $e(\theta\phi)=e(\theta)e(\phi)$. For a simplicial set $X$, its edgewise subdivision $\operatorname{esd}X$ is precomposition by $e$. Thus $(\operatorname{esd}X)_n=X_{2n+1}$, with structure maps $X(e(\theta))$.

**Theorem 85.2 (twisted arrow nerve).** For every small category $C$, there is a natural simplicial isomorphism
$$
N(\operatorname{Tw}(C))\cong\operatorname{esd}(NC).
$$

**Proof.** An $n$-simplex on the left consists of twisted arrow objects $f_i:x_i\to y_i$ for $0\le i\le n$, and adjacent morphisms $(u_i,v_i):f_{i-1}\to f_i$ for $1\le i\le n$. By the composition condition, they are entirely determined by a chain in the original category:
$$
x_n\longrightarrow\cdots\longrightarrow x_0
 \xrightarrow{f_0}y_0\longrightarrow\cdots\longrightarrow y_n .
$$
This is a $(2n+1)$-simplex of $NC$. Conversely, given this chain, set $f_i$ equal to the central composite from $x_i$ to $y_i$. The corresponding adjacent edges give the left and right components, so the constructions are inverse. For $\theta:[m]\to[n]$, the left side selects the subsequence $f_{\theta(0)},\ldots,f_{\theta(m)}$, using identities for repetitions and composing for skipped indices. The right side selects $x_{\theta(m)},\ldots,x_{\theta(0)}$ in the reversed block and $y_{\theta(0)},\ldots,y_{\theta(m)}$ in the forward block, also composing along skipped indices. The central arrow becomes $f_{\theta(0)}$. Thus the bijections respect every simplicial structure map. Applying any functor arrowwise preserves these constructions, giving naturality. $\square$

This is an exact isomorphism at the level of ordinary categories. Higher category theory also uses this edgewise subdivision; see [the use of this functor in work on infinity operads](https://doi.org/10.1112/topo.70003). We have not proved its fibration properties for general quasicategories here.

## Exercises

<div data-mb-exercise="ct-85-1">

**85.1** List all objects and nonidentity arrows of $\operatorname{Tw}([1])$. Is it the same chain-shaped category as the ordinary arrow category?

</div>

<div data-mb-exercise="ct-85-2">

**85.2** For the finite chain $[2]$, count the objects and nonidentity arrows of the twisted arrow category. Which intervals receive an arrow from $[1,1]$?

</div>

<div data-mb-exercise="ct-85-3">

**85.3** Fix a finite group $G$. Count the objects and morphisms of the twisted arrow category of its one-object category. Why cannot distinct lifts indexed by $u$ be identified?

</div>

<div data-mb-exercise="ct-85-4">

**85.4** Let $\theta:[1]\to[2]$ satisfy $\theta(0)=0,\theta(1)=2$. Compute the four values of $e(\theta):[3]\to[5]$ and explain which four endpoints it selects.

</div>

<div data-mb-exercise="ct-85-5">

**85.5** Given a chain $a\to b\to c\to d$ in the original category, write the corresponding twisted arrow morphism. Explain why the nerve in dimensions $0$ and $1$ agrees with the subdivision definition.

</div>
