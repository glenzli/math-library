# Chapter 86 — Turning Endpoint Compatibility into Ordinary Limits and Colimits

A two-variable functor can change in different directions along its two inputs. Taking only its diagonal values usually does not produce the end or coend: the constraints between endpoints must be transferred along every nonidentity arrow as well. The twisted arrow category of the preceding chapter organizes these transfers into an ordinary diagram. Its limits collect compatible values, and its colimits identify representatives that must agree. Here we check both universal properties and their arrow directions one by one, then compute natural transformation families and a tensor-like quotient in sets. These constructions help prevent confusion about the contravariant direction.

Prerequisites: [Twisted Arrow Categories and Edgewise Subdivision](85_twisted_arrow_categories_and_edgewise_subdivision.md), [Ends and Coends](11_ends_and_coends.md).

## 86.1 Recovering a cone on the twisted arrow diagram from a wedge

Fix a small category $C$, a category $D$, and a functor $F:C^{\mathrm{op}}\times C\to D$. For $u:x'\to x$ and $v:y\to y'$, abbreviate $F(u,v):F(x,y)\to F(x',y')$, omitting the opposite notation on the first component.

A wedge with vertex $T\in D$ consists of arrows $p_x:T\to F(x,x)$ for $x\in C$ such that, for each $f:x\to y$,
$$
F(1_x,f)p_x=F(f,1_y)p_y:T\to F(x,y).
$$
An end is their universal source: a unique arrow to the end is equivalent to giving a wedge.

Let $\pi:\operatorname{Tw}(C)\to C^{\mathrm{op}}\times C$ be the preceding projection. Given a wedge, define for every twisted arrow object $f:x\to y$
$$
q_f=F(1_x,f)p_x=F(f,1_y)p_y .
$$
For a twisted arrow morphism $(u,v):f\to g$ with $g=vfu$, check the cone compatibility:
$$
\begin{aligned}
F(u,v)q_f
 &=F(u,vf)p_x\\
 &=F(1_{x'},vf)F(u,1_x)p_x\\
 &=F(1_{x'},vfu)p_{x'}=q_g.
\end{aligned}
$$
The intermediate step uses wedge compatibility at $u$. The object types agree throughout: for instance, $F(u,1_x)p_x$ lands in $F(x',x)$. Conversely, given a cone $q_f:T\to F(x,y)$ over $F\pi$, set $p_x=q_{1_x}$. The twisted arrow category contains the morphism $(1_x,f)$ from $1_x$ to $f$, and $(f,1_y)$ from $1_y$ to $f$. Cone compatibility recovers the wedge equality and forces the original $q_f$ to be given by the preceding formula from $p$. The correspondences are inverse and natural in the source $T$: precomposing an arrow merely precomposes every component.

**Theorem 86.1 (the end as a twisted arrow limit).** If either object below exists, so does the other, and they are naturally isomorphic:
$$
\int_{x\in C} F(x,x)\ \cong\ \lim_{\operatorname{Tw}(C)}(F\pi).
$$

**Proof.** The natural bijection between cones and wedges established above says that the universal objects representing the two sorts of family represent the same functor. Their respective universal families produce arrows in both directions; uniqueness forces their composites to be identities. The isomorphism therefore preserves all specified components, not merely the objects. $\square$

## 86.2 The coend reverses both the category and the endpoint positions

A cowedge consists of $j_x:F(x,x)\to T$ such that, for every $f:x\to y$,
$$
j_x F(f,1_x)=j_y F(1_y,f):F(y,x)\to T .
$$
The common source is the reversed cross-term $F(y,x)$, not $F(x,y)$. Define $\pi':\operatorname{Tw}(C)^{\mathrm{op}}\to C^{\mathrm{op}}\times C$ by sending $f:x\to y$ to $(y,x)$. For an original twisted morphism $(u,v):f\to g$, the reversed arrow $g\to f$ projects to $(v^{\mathrm{op}},u)$. This has the correct base source $(y',x')$ and target $(y,x)$. Identities and composition follow by reversing and then swapping the factors.

From a cowedge, define cocone components
$$
k_f=j_x F(f,1_x)=j_y F(1_y,f).
$$
For an original twisted morphism $(u,v):f\to g$, the cocone condition is $k_f F(v,u)=k_g$, where the domain of $k_f$ is $F(y,x)$. Direct calculation gives
$$
\begin{aligned}
k_f F(v,u)
 &= j_x F(vf,u)\\
 &= j_x F(1_x,u)F(vf,1_{x'})\\
 &= j_{x'} F(u,1_{x'})F(vf,1_{x'})\\
 &= j_{x'} F(vfu,1_{x'})=k_g .
\end{aligned}
$$
The third line applies the cowedge condition to $u:x'\to x$. Conversely, set $j_x=k_{1_x}$ from a cocone. Compatibility for the reversals of the two twisted arrows in the preceding section recovers both endpoint equalities and every original component. This is a bijection natural in the target $T$.

**Theorem 86.2 (the coend as a reversed twisted arrow colimit).** Existence of the two objects is equivalent, with a natural isomorphism preserving their components:
$$
\int^{x\in C}F(x,x)\ \cong
\operatorname*{colim}_{\operatorname{Tw}(C)^{\mathrm{op}}}(F\pi').
$$

**Proof.** The natural bijection of cowedges and cocones was proved above. Their universal cocones induce arrows between the representing objects; uniqueness forces both composites to be identities. $\square$

For the ordinary categorical construction, see [Mac Lane's original exercise on ends and twisted arrows](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/maclanecat.pdf#page=232). The opposite orientations are not decorative notation. If we merely replace $\operatorname{Tw}(C)$ by its opposite without swapping endpoints, the required functor will generally not even be correctly typed.

## 86.3 Compatible families and quotients in sets

For example, let $P,Q:C\to\mathbf{Set}$, and set
$$
F(x,y)=\operatorname{Hom}_{\mathbf{Set}}(P(x),Q(y)).
$$
In sets, a wedge from a point chooses maps $p_x:P(x)\to Q(x)$ satisfying $Q(f)p_x=p_yP(f)$, precisely the naturality condition. The underlying set of the end is therefore $\operatorname{Nat}(P,Q)$.

Next take $W:C^{\mathrm{op}}\to\mathbf{Set}$ and $P:C\to\mathbf{Set}$, and set $F(x,y)=W(x)\times P(y)$. The coend in sets can be written explicitly as
$$
\left(\coprod_{x\in C} W(x)\times P(x)\right)/\!\sim,
$$
where the smallest equivalence relation is generated, for each $f:x\to y$, $w\in W(y)$ and $p\in P(x)$, by
$$
(W(f)w,p)_x\sim(w,P(f)p)_y
$$
The subscripts label the summands of the disjoint union. Indeed, a family of functions into any set descends to the quotient precisely if it agrees on these generating pairs, which are exactly the cowedge conditions. The quotient therefore has the coend's universal property.

Fix an object $c\in C$ and take $W(x)=C(x,c)$. Send a quotient class $[w,p]_x$ to $P(w)p\in P(c)$. The generating pairs have equal image since $P(wf)p=P(w)P(f)p$. The reverse map sends $z\in P(c)$ to $[1_c,z]_c$. One composite is immediately the identity, while each $[w,p]_x$ equals $[1_c,P(w)p]_c$ by the generating relation for the arrow $w:x\to c$. Thus the maps are inverse, giving the concrete co-Yoneda identity
$$
\int^{x\in C}C(x,c)\times P(x)\cong P(c).
$$
The identification of different representatives of the same element is explicit, rather than a comparison of set cardinalities.

## Exercises

<div data-mb-exercise="ct-86-1">

**86.1** Let $C=[1]$ with its unique nonidentity arrow $f:0\to1$. For a set-valued bifunctor $F$, express the end as a pullback, specifying the two maps to the common target.

</div>

<div data-mb-exercise="ct-86-2">

**86.2** For the same $C=[1]$, express the coend as a pushout, specifying the common source and both maps. Why cannot we use the cross-term from the preceding exercise?

</div>

<div data-mb-exercise="ct-86-3">

**86.3** For a one-object group category, let the functors $P,Q$ be left group actions on two sets. Explain why their natural transformations are precisely the equivariant functions.

</div>

<div data-mb-exercise="ct-86-4">

**86.4** Take $C=[1]$, $P(0)=\{a,b\},P(1)=\{c\}$ with $P(f)$ constant, and the constant weight $W(0)=W(1)=\{*\}$. Compute the coend classes and their cardinality.

</div>

<div data-mb-exercise="ct-86-5">

**86.5** For any small category and a functor $P:C\to\mathbf{Set}$, fix $c$. Use the co-Yoneda map above to show that if $w=vu$ with $u:x\to y,v:y\to c$, the three classes $[w,p]_x,[v,P(u)p]_y,[1_c,P(w)p]_c$ are the same quotient class.

</div>
