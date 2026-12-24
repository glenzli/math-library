# Chapter 67 — Lawvere Distances and the Composition of Cost Tables

Shortest paths do not average two distances. They fix the endpoints and compare the total costs through all intermediate points. The categorical treatment makes this a composition of generalized arrows. Since costs may be asymmetric or infinite, we keep the starting, intermediate, and ending coordinates distinct, especially when reading the two inequalities of an adjunction.

## 67.1 Reverse the order, not the numerical cost

Recall the Lawvere example of [Chapter 10](10_enriched_categories.md). A Lawvere metric space on a set $X$ assigns $d_X:X\times X\to[0,\infty]$ with $d_X(x,x)=0$ and the triangle inequality in the usual numerical order. It need not be symmetric or distinguish different points by positive distances. Infinity absorbs any nonnegative addend, and the empty infimum is infinity. A functor is a nonexpansive map, that is, $d_Y(fx,fx')\le d_X(x,x')$.

A metric module $\Phi:X\nrightarrow Y$ is a cost table satisfying
$$
 d_X(x',x)+\Phi(x,y)+d_Y(y,y')\ \ge\ \Phi(x',y').
 \tag{67.1}
$$
The source detour is $x'\to x$, and the target detour is $y\to y'$. Taking either detour to be an identity gives the two endpoint conditions; applying those two conditions in sequence recovers (67.1).

## 67.2 Fix the endpoints and vary only the intermediate coordinate

**Proposition 67.1.** Metric modules compose and have identities by
$$
 (\Psi\circ\Phi)(x,z)=\inf_{y\in Y}\bigl(\Phi(x,y)+\Psi(y,z)\bigr),
 \qquad \operatorname{id}_X(x,x')=d_X(x,x').
 \tag{67.2}
$$
This composition satisfies associativity and the unit laws.

**Proof.** The source condition follows by individually fixing an intermediate point $y$: adding $d_X(x',x)$ on the source side bounds the cost in which $\Phi(x,y)$ is replaced by the no-larger detour estimate $\Phi(x',y)$. Then take the infimum over all $y$. Use the target condition for $\Psi$ at the other end. Adding a fixed nonnegative cost commutes with infima, including infinity and the empty index set. Both associations of a triple composite take the infimum of the same total cost over two intermediate coordinates. For the source unit, (67.1) makes every candidate cost at least $\Phi(x,y)$, and taking the source intermediate point to be $x$ attains it. For the target unit, use $y$ as the intermediate point. $\square$

If only the diagonal distances are zero and all other distances are infinite, every cost table is a module. In that case (67.2) is min-plus matrix multiplication: sum costs on one route, then minimize over alternatives.

## 67.3 A nonexpansive map gives an adjoint pair

Compare modules in reverse order: $\Phi\preceq\Psi$ means that every entry satisfies $\Phi(x,y)\ge\Psi(x,y)$. Inequalities displayed without $\preceq$ below still use the usual numerical order.

**Theorem 67.2.** A nonexpansive map $f:X\to Y$ defines
$$
 f_*(x,y)=d_Y(fx,y),\qquad f^*(y,x)=d_Y(y,fx).
 \tag{67.3}
$$
Both tables are modules, and $f_*\dashv f^*$:
$$
 \operatorname{id}_X\preceq f^*\circ f_*,
 \qquad f_*\circ f^*\preceq\operatorname{id}_Y.
 \tag{67.4}
$$

**Proof.** For $f_*$, on the source side first replace $d_X(x',x)$ by the non-larger cost $d_Y(fx',fx)$, then use the triangle inequality of $Y$. The target side follows directly by the triangle inequality. For $f^*$, the side involving $f$ is the target side; the same arguments apply. For fixed $x,x'$, the triangle inequality and the intermediate choice $y=fx$ give the two bounds for the equality in
$$
 (f^*\circ f_*)(x,x')=\inf_{y\in Y}\bigl(d_Y(fx,y)+d_Y(y,fx')\bigr)=d_Y(fx,fx')\le d_X(x,x').
$$
In reverse order this is the unit. Every term in the other composite costs at least the direct distance from $y$ to $y'$, so
$$
 (f_*\circ f^*)(y,y')=\inf_{x\in X}\bigl(d_Y(y,fx)+d_Y(fx,y')\bigr)\ge d_Y(y,y').
$$
This is the counit; it does not require finding a preimage for every $y$. $\square$

When the source is a singleton, (67.4) permits generalized points not directly supplied by existing points. The next chapter checks when such a point amounts exactly to a missing Cauchy limit.

## Exercises

<div data-mb-exercise="ct-67-1">

**67.1** On $\mathbb R$ take $d(x,y)=\max\{0,y-x\}$. Verify the Lawvere metric conditions and show that $x\mapsto x+c$ is nonexpansive, while $x\mapsto -x$ need not be.

</div>

<div data-mb-exercise="ct-67-2">

**67.2** Give two points the distances $d(0,1)=1$ and $d(1,0)=3$, with zero diagonal. For a module from the singleton, let its costs be $u=\Phi(*,0)$ and $v=\Phi(*,1)$. What inequalities are required? What changes for a module in the opposite direction?

</div>

<div data-mb-exercise="ct-67-3">

**67.3** Between two-point spaces having zero diagonal distances and infinite off-diagonal distances, take the tables $P=\left(\begin{smallmatrix}2&5\\\infty&1\end{smallmatrix}\right)$ and $Q=\left(\begin{smallmatrix}4&0\\1&3\end{smallmatrix}\right)$. Compute $Q\circ P$ and identify an entry admitting two different optimal intermediate points.

</div>

<div data-mb-exercise="ct-67-4">

**67.4** Suppose $\varphi:1\nrightarrow X$ and $\psi:X\nrightarrow1$ are adjoint, and $\varphi(x)=\psi(x)=0$ for some $x$. Prove that $\varphi(y)=d_X(x,y)$ and $\psi(y)=d_X(y,x)$. What must hold between two points satisfying the zero conditions?

</div>

<div data-mb-exercise="ct-67-5">

**67.5** For nonexpansive maps $f:X\to Y$ and $g:Y\to Z$, prove directly from (67.2) that $g_*\circ f_*=(gf)_*$. Identify a particular optimal intermediate point and the map whose nonexpansiveness is needed for the lower bound.

</div>

[See the solutions](SOLUTIONS.md#chapter-67)
