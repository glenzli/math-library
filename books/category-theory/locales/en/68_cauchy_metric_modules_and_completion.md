# Chapter 68 — Recovering a Missing Limit from Two Cost Tables

Drawing a missing limit outside a space does not tell us its distances from existing points. Instead, record two cost tables, one going from the proposed point and one returning to it. If the tables are adjoint, some sequence of existing points has both travel costs tending to zero. In an ordinary symmetric metric this sequence gives exactly the proposed limit's full distance data. We will construct the completed metric directly from the tables, without first assuming a larger ambient space.

## 68.1 Generalized points defined by adjoint modules

In this section $(X,d)$ is a nonempty ordinary metric space, with finite symmetric distances. Write $1$ for the singleton. Using the conventions of [Chapter 67](67_lawvere_metric_modules_and_inf_sum_composition.md), modules $\varphi:1\nrightarrow X$ and $\psi:X\nrightarrow1$ are functions of one argument. They are left and right adjoints precisely when
$$
 \inf_{x\in X}(\varphi(x)+\psi(x))=0,\qquad
 d(x,y)\le \psi(x)+\varphi(y)\quad(x,y\in X).
 \tag{68.1}
$$
The first condition is the unit at the singleton; the second is the counit obtained by composing through it. Both functions must still satisfy their module propagation conditions.

**Theorem 68.1.** Adjoint pairs of modules on a symmetric metric space arise exactly from Cauchy sequences. A Cauchy sequence $x_n$ gives
$$
 \varphi(y)=\psi(y)=\lim_n d(x_n,y).
 \tag{68.2}
$$
Conversely every adjoint pair arises this way.

**Proof.** For an adjoint pair use (68.1) to choose $x_n$ with $\varphi(x_n)+\psi(x_n)<2^{-n}$ ($n\ge1$). The propagation conditions and finiteness of distances make both tables finite everywhere. The counit gives $d(x_n,x_m)\le\psi(x_n)+\varphi(x_m)$, so the sequence is Cauchy. Fix $y$; propagation and the counit give
$$
 \varphi(y)-\varphi(x_n)\le d(x_n,y)\le\varphi(y)+\psi(x_n).
$$
Let $n$ tend to infinity to obtain the formula for the left weight $\varphi$. Reversing the trip gives $\psi(y)-\psi(x_n)\le d(y,x_n)\le\psi(y)+\varphi(x_n)$, so symmetry makes the two limits the same.

Conversely, for a Cauchy sequence, $d(x_n,y)$ is real Cauchy for each fixed $y$. Limits in the triangle inequality give propagation. The estimate $d(x,y)\le d(x,x_n)+d(x_n,y)$ gives the counit, and $\varphi(x_n)=\lim_m d(x_m,x_n)\to0$ gives the unit. Here the limit in $m$ is taken at fixed $n$ before varying $n$; no uncontrolled interchange of the two indices is needed. $\square$

## 68.2 A metric on the distance tables

Let $\widehat X$ be the set of left weights in (68.2), with
$$
 \delta(\varphi,\chi)=\sup_{y\in X}|\varphi(y)-\chi(y)|,\qquad
 \iota(x)=d(x,-).
 \tag{68.3}
$$
Left and right weights agree here. Propagation and (68.1) give, for fixed $x$,
$$
 \delta(\iota(x),\varphi)=\varphi(x).
 \tag{68.4}
$$
Indeed they give $\varphi(y)-d(x,y)\le\varphi(x)$ and $d(x,y)-\varphi(y)\le\varphi(x)$, and the upper bound is achieved at $y=x$. This also shows distances between weights are finite: using any point $x$ as a reference gives $\delta(\varphi,\chi)\le\varphi(x)+\chi(x)$. Symmetry, the triangle inequality, and separation of distinct functions follow from the supremum formula. Thus $\widehat X$ is an ordinary metric space and $\iota$ is isometric.

**Theorem 68.2.** The map $\iota:X\to\widehat X$ is the ordinary metric completion: it has dense image, and $\widehat X$ is complete. Every nonexpansive map from $X$ to a complete metric space extends uniquely to $\widehat X$.

**Proof.** For $\varphi$ take the sequence $x_n$ supplied by Theorem 68.1. Then $\varphi(x_n)\to0$, and (68.4) gives density. If $(\varphi_n)_n$ is Cauchy in $\widehat X$, choose $x_n$ with $\delta(\iota(x_n),\varphi_n)<2^{-n}$. Since $\iota$ is isometric, the triangle inequality makes $(x_n)_n$ Cauchy in $X$. Define its weight $\varphi$ by (68.2). Equation (68.4) gives $\delta(\iota(x_n),\varphi)\to0$, hence $\varphi_n\to\varphi$.

For nonexpansive $f:X\to Z$ with $Z$ complete, approximate each $\varphi$ by old points $x_n$, and define the extension there as $\lim_n f(x_n)$. Another approximating sequence $y_n$ satisfies $d(x_n,y_n)\to0$, since their images both approach $\varphi$, so the result is independent of the choice. Taking limits in the nonexpansive estimates on pairs of approximating points proves the extension is nonexpansive. It is unique by continuity and agreement with $f$ on the dense subspace. $\square$

The empty space has no adjoint pair because the empty infimum is not zero; its completion is empty. For asymmetric metrics the two tables should not be identified in advance. The final exercise gives a condition under which a representing point can still be read from round-trip distances.

## Exercises

<div data-mb-exercise="ct-68-1">

**68.1** For $X=\mathbb Q$ with its usual metric, check that $\varphi(q)=\psi(q)=|q-\sqrt2|$ is an adjoint pair not represented by any $x\in X$.

</div>

<div data-mb-exercise="ct-68-2">

**68.2** In a nonempty metric space fix $x_0$ and $c>0$. Show that $\varphi(y)=d(x_0,y)+c$ is a module from the singleton but cannot be the left weight of an adjoint pair. Why does nonexpansiveness alone not suffice?

</div>

<div data-mb-exercise="ct-68-3">

**68.3** If $(x_n)_n$ and $(y_n)_n$ define weights $\varphi,\chi$, prove $\delta(\varphi,\chi)=\lim_n d(x_n,y_n)$. Deduce that equivalent Cauchy sequences define the same weight.

</div>

<div data-mb-exercise="ct-68-4">

**68.4** If $X$ has countable dense subset $D$, show $\iota[D]$ is dense in $\widehat X$. First approximate a weight by some $x\in X$, then approximate that point by $D$, and give an explicit error estimate.

</div>

<div data-mb-exercise="ct-68-5">

**68.5** For a Lawvere space $X$ with finite distances, suppose $d_s(x,y)=\max\{d(x,y),d(y,x)\}$ is a complete ordinary metric. Prove that any adjoint pair $\varphi,\psi$ is represented by an existing point, with $\varphi(y)=d(x,y)$ and $\psi(y)=d(y,x)$. Do not assume the two tables are equal.

</div>

[See the solutions](SOLUTIONS.md#chapter-68)
