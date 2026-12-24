# Chapter 70 — When Can Many One-Way Travel Budgets Be Met Together?

Each known location can have one budget for a trip to a new point and another for the return. If an old cost between two locations exceeds the combined budget for both legs through the new point, there is no solution. In the tight-table space of the preceding chapter this necessary condition is also sufficient. The proof combines all upper bounds into two tables and then lowers them to a tight feasible pair. The criterion also tests whether the space is already large enough: a pair of compatible budgets with no solution witnesses a missing point.

## 70.1 Keep the two legs in order

Use the finite nonempty separated directed metric space $X$ and the tight-pair space $\mathcal I(X)$ of [Chapter 69](69_directed_isbell_conjugacy_and_two_point_rectangles.md). Let the centers be $P_i=(\phi_i,\psi_i)$ for $i\in J$, with finite nonnegative bounds $\alpha_i,\beta_i$. Seek a tight pair $Q$ such that
$$
 D(P_i,Q)\le\alpha_i,\qquad D(Q,P_i)\le\beta_i
 \qquad(i\in J).
 \tag{70.1}
$$
The budget for resident $i$ to **go to** the new location is $\alpha_i$, and the budget for resident $j$ to **return from** it is $\beta_j$. The triangle inequality therefore forces $D(P_i,P_j)\le\alpha_i+\beta_j$. We do not add the two inbound budgets, and cannot exchange the kinds of budget while keeping the same origin and destination.

**Theorem 70.1.** In $\mathcal I(X)$, (70.1) is solvable if and only if $D(P_i,P_j)\le\alpha_i+\beta_j$ for every $i,j\in J$.

**Proof.** Necessity is the triangle inequality. For nonempty $J$, put
$$
 \Phi(x)=\inf_{i\in J}(\phi_i(x)+\alpha_i),\qquad
 \Psi(y)=\inf_{j\in J}(\psi_j(y)+\beta_j).
 \tag{70.2}
$$
Fix old points $x,y\in X$ and choose independently variable indices $i,j\in J$. By (69.4) and the assumption, $\phi_j(x)\le\phi_i(x)+D(P_i,P_j)\le\phi_i(x)+\alpha_i+\beta_j$. Feasibility of $P_j$ gives
$$
 d(x,y)\le\phi_j(x)+\psi_j(y)
           \le(\phi_i(x)+\alpha_i)+(\psi_j(y)+\beta_j).
 \tag{70.3}
$$
This holds for every pair $i,j$, so the two infima can be taken independently, giving $d(x,y)\le\Phi(x)+\Psi(y)$. Both tables are nonnegative and finite since $J$ is nonempty and costs are finite. Use the two-step tightening of Chapter 69 to pick $Q=(\phi,\psi)$ below $(\Phi,\Psi)$. Now $\phi(x)\le\phi_i(x)+\alpha_i$ and $\psi(y)\le\psi_i(y)+\beta_i$ give (70.1) using the first and second expressions in (69.4), respectively. An empty index set imposes no constraint, so the pair from any old point suffices. $\square$

## 70.2 Add points one at a time, and see why the enlargement is minimal

Spaces here may be infinite, with finite separated distances that need not be symmetric. A map $f:S\to Z$ is **nonexpansive** if $D_Z(f(u),f(v))\le D_S(u,v)$ for each ordered pair $u,v\in S$. An isometric embedding has equality in both directions. A space $Z$ is **injective** if every nonexpansive map defined on a subspace extends to the whole ambient space.

**Theorem 70.2.** The space $\mathcal I(X)$ is injective. Every nonexpansive self-map $r:\mathcal I(X)\to\mathcal I(X)$ fixing each old point $\iota(x)$ is the identity. In particular, no proper injective subspace of $\mathcal I(X)$ contains all the old points.

**Proof.** Suppose a map is defined on $S$ and one point $w$ is to be added. Use the existing images $P_i=f(i)$ as centers, with $\alpha_i=D_S^\ast(i,w)$ and $\beta_i=D_S^\ast(w,i)$, where $D_S^\ast$ denotes the ambient cost including $w$. Nonexpansiveness and the ambient triangle inequality give $D(P_i,P_j)\le D_S^\ast(i,j)\le\alpha_i+\beta_j$. Theorem 70.1 supplies a legal image for $w$. For general extension, order the partial extensions by extension of functions. The union of a chain is a map, and any two of its domain points occur together in a single member of the chain, so nonexpansiveness is preserved. A maximal extension exists by Zorn's lemma; if any point is missing, the one-point construction extends it, a contradiction.

Now write $P=(\phi,\psi)$ and $r(P)=(\phi',\psi')$. For a fixed old point $x$, (69.5) and the fixing property of $r$ give
$$
 \phi'(x)=D(\iota(x),r(P))\le D(\iota(x),P)=\phi(x),
 \qquad
 \psi'(x)=D(r(P),\iota(x))\le D(P,\iota(x))=\psi(x).
$$
Both tight tables lie below the original pair, so minimality gives $r(P)=P$. If an injective $Z\subseteq\mathcal I(X)$ contains the old points, extend the identity of $Z$ to a map $\mathcal I(X)\to Z$ and compose with inclusion. This is a self-map $r$ fixing the old points and thus the identity, so $Z=\mathcal I(X)$. $\square$

This makes the tight-table space an **injective envelope** of the original space. It extends nonexpansive mappings with both directions respected, rather than merely adding Cauchy limits. The two-point directed rectangle appears because the two endpoints alone cannot meet every pair of inward and outward budgets.

## Exercises

<div data-mb-exercise="ct-70-1">

**70.1** In the rectangle with $d(0,1)=3,\ d(1,0)=1$, use the old points as centers. Give center $0$ the budgets $(\alpha_0,\beta_0)=(1,1/2)$ and center $1$ the budgets $(\alpha_1,\beta_1)=(1/2,2)$. Solve (70.1) for all $\phi=(u,v)$.

</div>

<div data-mb-exercise="ct-70-2">

**70.2** With the same two costs, change to $(\alpha_0,\beta_0)=(1/2,2)$ and $(\alpha_1,\beta_1)=(1,1/2)$. Does the wrong test $D(P_i,P_j)\le\beta_i+\alpha_j$ pass? Is (70.1) actually solvable?

</div>

<div data-mb-exercise="ct-70-3">

**70.3** Let $P,Q$ be tight pairs, and suppose for every $x\in X$ both $D(\iota(x),Q)\le D(\iota(x),P)$ and $D(Q,\iota(x))\le D(P,\iota(x))$ hold. Prove $P=Q$. Use the rectangle to explain why the first set of bounds alone does not imply equality.

</div>

<div data-mb-exercise="ct-70-4">

**70.4** Let $X$ be the two-point space in Exercise 70.1. Add the tight pair in $\mathcal I(X)$ satisfying those budgets, to get a three-point subspace $W$. Show that the identity $X\to X$ has no nonexpansive extension from $X\subset W$ to $W\to X$, so the original two-point space is not injective.

</div>

<div data-mb-exercise="ct-70-5">

**70.5** Suppose two injective spaces each contain the same $X$ isometrically, and every nonexpansive self-map of either space fixing $X$ is the identity. Prove that there is a unique isometric isomorphism between them fixing $X$.

</div>

[Read the solutions to this chapter](SOLUTIONS.md#chapter-70)
