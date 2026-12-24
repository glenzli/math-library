# Chapter 77 — Lower Inputs and Compatible Boundaries at a Single Degree

When constructing the two-dimensional part of a simplicial set, the lower vertices and edges are already available. Degeneracies determine which two-dimensional elements must come from old edges; the three face maps say that each new element projects to a compatible boundary of old edges. These are different requirements. Reedy factorization packages each side into an object and links them by the maps that the lower diagram already determines.

## 77.1 Unique Factorization Down, Then Up

A **Reedy category** $\mathcal R$ has a degree $\deg(r)\in\mathbb N$ at each object and two wide subcategories $\mathcal R^-,\mathcal R^+$. Nonidentity inverse arrows lower degree strictly and nonidentity direct arrows raise it strictly. Every arrow $f:r\to s$ has a unique factorization
$$
r\xrightarrow{f^-}u\xrightarrow{f^+}s,\qquad f=f^+f^-.
$$
An arrow need not run in just one direction. A nonidentity arrow between same-degree objects can descend before returning to that degree. The intermediate object has degree at most the smaller of the endpoint degrees, so the full subcategory on degrees below $n$ retains the factorization of each of its arrows.

In the simplex category $\Delta$, use $\deg([n])=n$, with surjective monotone maps inverse and injective monotone maps direct. Any monotone map factors uniquely as the surjection onto the ordered enumeration of its image followed by the inclusion of that image. Taking the opposite $\Delta^{\mathrm{op}}$ exchanges the roles: direct arrows are opposites of surjections, while inverse arrows are opposites of injections. Thus for a simplicial diagram $X:\Delta^{\mathrm{op}}\to\mathcal C$, direct maps produce degeneracies and inverse maps read faces. See the [original systematic account by Riehl and Verity](https://arxiv.org/abs/1304.6871).

## 77.2 Two Objects Read Only Lower Degrees

Fix an object $r$. The left index objects are nonidentity direct arrows $u:s\to r$; an arrow from $u:s\to r$ to $u':s'\to r$ is a direct arrow $a:s\to s'$ with $u=u'a$. The right index objects are nonidentity inverse arrows $v:r\to t$; an arrow from $v:r\to t$ to $v':r\to t'$ is an inverse arrow $b:t\to t'$ with $v'=bv$. For a diagram $X:\mathcal R\to\mathcal C$, when the indicated colimits and limits exist, put
$$
L_rX=\operatorname{colim}_{u:s\to r,\ u\in\mathcal R^+\setminus\{\mathrm{id}_r\}}X_s,\qquad
M_rX=\lim_{v:r\to t,\ v\in\mathcal R^-\setminus\{\mathrm{id}_r\}}X_t.
$$
The **latching object** on the left collects all incoming degeneracy-like data to be placed in $X_r$. The **matching object** on the right packages a compatible boundary projected from $X_r$. Each index object has $\deg(s),\deg(t)<\deg(r)$. A full diagram gives $L_rX\to X_r\to M_rX$. The composite nevertheless depends only on its lower-degree restriction.

**Proposition 77.1 (Lower-degree comparison).** The lower data determine a unique natural arrow
$$
\gamma_r:L_rX\longrightarrow M_rX
$$
for which the component $X_s\to L_rX\to M_rX\to X_t$ for each pair $u:s\to r$ and $v:r\to t$ is $X(vu)$.

**Proof.** Fix the right index $v$ and take $X(vu)$ for each left index $u$. A left arrow with $u=u'a$ gives $X(vu)=X(vu')X(a)$, so these maps first descend from the colimit to $X_t$. Now varying $v$, the relation $v'=bv$ makes the resulting maps a cone, giving the unique map into $M_rX$. Both endpoints of $vu$ are in the full lower subcategory, even if the diagram does not yet interpret its factorization through $r$. Thus the construction does not need $X_r$. $\square$

## 77.3 Calculating the First Degrees of a Simplicial Set

For a simplicial set let $d_1$ read the source of an edge, $d_0$ its target, and $s_0$ send a vertex to its degenerate edge. In degree zero both indexing categories are empty, so $L_0X=\varnothing$ and $M_0X=1$. In degree one there is one incoming degeneracy and two faces, giving
$$
L_1X=X_0,\qquad M_1X=X_0\times X_0,\qquad \gamma_1(x)=(x,x).
$$
In degree two the nonidentity direct inputs are the two degeneracies from degree one and the unique input from degree zero. The latter factors through each of the degree-one inputs, yielding a pushout-shaped colimit
$$
L_2X=X_1\sqcup_{X_0}X_1
$$
where both maps from $X_0$ to $X_1$ are $s_0$.

On the right, degree two has three edges and three vertices. The inverse indexing arrows require the edge endpoints to equal their labelled vertices. Removing the duplicate vertex data, the matching object consists of compatible boundaries $(e_{01},e_{02},e_{12})$, with
$$
d_1e_{01}=d_1e_{02},\qquad d_0e_{01}=d_1e_{12},\qquad d_0e_{02}=d_0e_{12}.
$$
This requires compatible edge endpoints, but it does not supply a two-simplex with that boundary. A filling is separate data read from the map from $X_2$ to the matching object.

## 77.4 Exercises

<div data-mb-exercise="ct-77-1">

**77.1** For the monotone map $[4]\to[3]$ with value list $(0,0,2,2,3)$, write its lowering and raising maps. Why is the middle object $[2]$ rather than $[3]$?

</div>

<div data-mb-exercise="ct-77-2">

**77.2** In $\Delta^{\mathrm{op}}$, identify the two inverse arrows and the one direct input for degree one, and explain why $\gamma_1$ is the diagonal.

</div>

<div data-mb-exercise="ct-77-3">

**77.3** In degree two, list the values of the two surjections $[2]\to[1]$ used in $L_2X$. Explain why the two copies of $X_1$ do not simply form a disjoint union.

</div>

<div data-mb-exercise="ct-77-4">

**77.4** Let $X_0=\{a,b\}$, with degenerate loops $\ell_a,\ell_b$ and just one extra edge $e:a\to b$ in $X_1$. Determine which of $(\ell_a,e,e)$ and $(e,\ell_a,e)$ belongs to $M_2X$.

</div>

<div data-mb-exercise="ct-77-5">

**77.5** In a full simplicial set, let $a,b\in X_1$ satisfy $s_0a=s_1b$. Prove that they are degeneracies of the same vertex. Deduce whether $L_2X\to X_2$ is injective.

</div>
