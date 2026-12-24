# Chapter 83 — Putting a Direction of Time between Two Diagrams

Two functors may differ while still fitting into one picture. Put the original diagram at time zero and the revised diagram at time one. Join their values at each object by a vertical arrow, and ask for the resulting squares to commute. In a nerve, those squares are not extra rules: each consists of two triangles in a simplicial cylinder. When do the two endpoint diagrams and the proposed vertical arrows actually fill the cylinder? Ordinary categories give an exact answer. A plain chain of directed edges then shows why a single cylinder need not run backward or compose with another.

Prerequisites: [ordinary nerves and composition](82_ordinary_nerves_and_segal_reconstruction.md), [natural transformations](01_categories_functors_natural_transformations.md).

## Each simplex of a cylinder carries its own timetable

Write $\Delta[1]_n=\operatorname{Hom}_{\Delta}([n],[1])$. A timetable $\tau:[n]\to[1]$ in degree $n$ is weakly increasing: time may go from zero to one along the vertices, but not back again. The product $X\times\Delta[1]$ is formed degree by degree; its elements in degree $n$ are $(x,\tau)$, where $x\in X_n$. For $f,g:X\to Y$, a **directed simplicial homotopy** from $f$ to $g$ is a simplicial map
$$
H:X\times\Delta[1]\longrightarrow Y,\qquad
H_n(x,\underline 0)=f_n(x),\quad H_n(x,\underline 1)=g_n(x).
$$
Here $\underline 0,\underline 1$ denote the constant timetables on the current ordinal $[n]$. For each $\theta:[m]\to[n]$, the map satisfies
$$
H_m(\theta^*x,\tau\circ\theta)=\theta^*H_n(x,\tau).
$$
The endpoints constrain only the constant timetables. Mixed timetables are extra data, not an arbitrary interpolation between those values. If a fixed simplicial subset $A\subseteq X$ is to remain stationary, require $H|_{A\times\Delta[1]}=f|_A\circ\operatorname{pr}_A$ explicitly. The identity $f|_A=g|_A$ alone does not rule out a nontrivial loop at a point of $A$.

## A functor on the cylinder records exactly the naturality squares

**Theorem 83.1.** For ordinary categories $\mathcal C,\mathcal D$ and functors $F,G:\mathcal C\to\mathcal D$, natural transformations $F\Rightarrow G$ correspond bijectively to directed simplicial homotopies from $NF$ to $NG$.

**Proof.** Degree by degree, a string of arrows in $\mathcal C\times[1]$ consists of a string in $\mathcal C$ and a weakly increasing timetable. Restrictions along every ordinal map preserve that identification, so
$$
N(\mathcal C\times[1])\cong N\mathcal C\times\Delta[1].
$$
Full faithfulness of the nerve identifies a cylinder map with a unique functor $T:\mathcal C\times[1]\to\mathcal D$ that restricts to $F,G$ at the endpoints. For each $c$, set $\eta_c=T(1_c,0\to1)$. Fix an arrow $a:c\to d$. The mixed arrow $(a,0\to1)$ can be factored by taking either the horizontal or the vertical arrow first. Consequently,
$$
T(a,0\to1)=G(a)\circ\eta_c=\eta_d\circ F(a).
$$
This is precisely the naturality condition. Conversely, from a natural transformation $\eta$ set $T(c,0)=F(c),\,T(c,1)=G(c)$; use the given functors on same-time arrows and the displayed formula on mixed ones. The possible time triples are $(0,0,0),(1,1,1),(0,0,1),(0,1,1)$. The first two use functoriality. Fix composable $a:c\to d,b:d\to e$. At times $(0,0,1)$ the composite has value $\eta_e F(b)F(a)=\eta_e F(ba)$; at times $(0,1,1)$ it has value $G(b)G(a)\eta_c=G(ba)\eta_c$. Both give the prescribed mixed arrow, and the endpoint functors preserve identities. The constructions are inverse because the factorization forces each mixed value. $\square$

For posets viewed as categories, the pointwise inequalities $F(c)\le G(c)$ automatically give naturality: either route between the same endpoints, if it exists, gives their unique arrow. In categories with parallel arrows, merely choosing the components $\eta_c$ is not enough. The two routes around each square must be the **same** arrow. For another example, a terminal object $t$ gives a unique arrow $c\to t$ from each object $c$. These arrows give $\operatorname{id}_{\mathcal C}\Rightarrow\operatorname{const}_t$ and hence a cylinder toward the constant vertex in the nerve. An initial object reverses the direction.

## One cylinder is not an abbreviation for a path of edges

For $X=\Delta[0]$, a cylinder is just one directed edge, allowing an identity edge. In $Y=\Delta[1]$, there is an edge from $0$ to $1$ but not back. If $Y$ consists of two copies of $\Delta[1]$ joined at one endpoint, with nondegenerate edges $a\to b$ and $b\to c$, both successive cylinders exist but there is no **single** cylinder from $a$ to $c$. Gluing the edges has not added a third edge. A directed cylinder is neither a symmetric or transitive relation in arbitrary targets nor a certificate of natural isomorphism in a nerve.

For an ordinary nerve, consecutive transformations can be composed. In fact they give $\mathcal C\times[2]\to\mathcal D$: the two components compose to provide the time arrow $0\to2$, and the horizontal and mixed arrows use the same preceding rules. That third time arrow is not automatically provided by an arbitrary simplicial set. Kerodon gives further context in its sections on [homotopy and Kan complexes](https://kerodon.net/tag/00TR) and [natural transformations](https://kerodon.net/tag/01DF); here the proof concerns ordinary nerves and the limits of the general cylinder construction.

## Exercises

<div data-mb-exercise="ct-83-1">

**83.1** Regard $[2],[3]$ as poset categories and set $F(j)=j,\ G(j)=j+1$. Give the natural transformation. Evaluate its cylinder on the source arrow $0\to2$ with times $(0,1)$ and on the source path $0\to1\to2$ with times $(0,0,1)$.

</div>

<div data-mb-exercise="ct-83-2">

**83.2** Let $Y$ be the two-edge gluing with nondegenerate edges $a\to b,b\to c$. List every single directed homotopy among the three maps from a point to $Y$. Use it to disprove symmetry and transitivity separately.

</div>

<div data-mb-exercise="ct-83-3">

**83.3** Let $\mathcal D$ be the free category on a four-vertex square with arrows $a\to b,a\to c,b\to d,c\to d$, with no imposed identity between the composites. Take $F,G:[1]\to\mathcal D$ to select the horizontal arrows $a\to b,c\to d$. Do the vertical arrows define a natural transformation? What single relation on the target changes the answer?

</div>

<div data-mb-exercise="ct-83-4">

**83.4** Let $A=N\mathcal C'$, where $\mathcal C'\subseteq\mathcal C$ need not be full. For this fixed $A$, assuming $F|_{\mathcal C'}=G|_{\mathcal C'}$, show that the cylinder is stationary on $A$ exactly when $\eta_c$ is an identity for every $c\in\mathcal C'$. Why do these components suffice?

</div>

<div data-mb-exercise="ct-83-5">

**83.5** Given $F\xRightarrow{\eta}G\xRightarrow{\nu}K$, evaluate the mixed arrow $(a,0\to2)$ in $\mathcal C\times[2]$, with its correct direction. Identify the transformations on the three time edges of $\Delta[2]$.

</div>
