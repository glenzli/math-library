# Chapter 69 — Assigning a New Point Two Tables of Travel Costs

When a trip to the station and the return trip have different costs, adding a virtual location requires two tables: costs from old points to the new point, and costs in the reverse direction. Requiring that the new route never undercut the old one gives inequalities but does not tell us how far to lower both tables. At pairs that cannot be lowered further, two old points can turn into a whole directed rectangle.

## 69.1 Fix the destination, then vary the origin

Use the directed metrics of [Chapter 67](67_lawvere_metric_modules_and_inf_sum_composition.md). Let $X$ be finite and nonempty and let $d:X^2\to[0,\infty)$ have $d(x,x)=0$ and satisfy the triangle inequality. Symmetry is not assumed. Let $\phi(x)$ mean the cost from old point $x$ to the new point, and let $\psi(y)$ mean the cost from the new point to old point $y$. Call a pair of nonnegative, finite tables $(\phi,\psi)$ **feasible** if
$$
 d(x,y)\le\phi(x)+\psi(y)\qquad(x,y\in X).
 \tag{69.1}
$$
Here $x$ is always the origin and $y$ is always the destination. The slots cannot be interchanged in this formula to describe a different trip. Write $\mathcal F$ for the set of feasible pairs.

Write $u_+=\max\{u,0\}$ and update the two tables by the maximum operators
$$
 (A\phi)(y)=\max_{x\in X}(d(x,y)-\phi(x))_+,
 \qquad
 (B\psi)(x)=\max_{y\in X}(d(x,y)-\psi(y))_+.
 \tag{69.2}
$$
To compute one entry of $A\phi$, fix destination $y$ and vary the origin; for $B\psi$, fix origin $x$ and vary the destination. Rearranging each inequality gives
$$
 \psi\ge A\phi\quad\Longleftrightarrow\quad
 (\phi,\psi)\in\mathcal F
 \quad\Longleftrightarrow\quad\phi\ge B\psi.
 \tag{69.3}
$$
Both operators reverse the pointwise order. Call a pair **tight** if $\psi=A\phi$ and $\phi=B\psi$. Tightness is equivalent to minimality among feasible pairs ordered pointwise in both tables.

**Proof.** If a tight $(\phi,\psi)$ dominates a feasible $(\phi',\psi')$, then $\phi'\ge B\psi'\ge B\psi=\phi$. Hence $\phi'=\phi$, and then $\psi'\ge A\phi=\psi$, giving equality of both tables. Conversely, every feasible pair can be lowered first to $\phi'=B\psi$ and then to $\psi'=A\phi'$; by (69.3), $\phi'\le\phi,\ \psi'\le\psi$, and the new pair is feasible. Now $B\psi'\le\phi'$ by feasibility, while order reversal gives $B\psi'\ge B\psi=\phi'$. Thus the new pair is tight. A minimal pair must already equal its tightened pair. This two-step procedure does not claim that different update orders give the same tight pair. $\square$

## 69.2 The two tables give the same directed distance

**Proposition 69.1.** For tight pairs $P=(\phi,\psi)$ and $Q=(\phi',\psi')$, set
$$
 D(P,Q)=\max_{x\in X}(\phi'(x)-\phi(x))_+
       =\max_{y\in X}(\psi(y)-\psi'(y))_+ .
 \tag{69.4}
$$
The two computations agree and give a separated directed metric on the set $\mathcal I(X)$ of tight pairs.

**Proof.** If the left maximum is $r$, then $\phi'(x)\le\phi(x)+r$ for each $x$. For a fixed destination $y$, bound every candidate in the formula for $A$, then take the maximum to get $\psi(y)\le\psi'(y)+r$. If the right maximum is $s$, then $\psi(y)\le\psi'(y)+s$ for each $y$. Fix origin $x$ and apply the same estimate to $B$ to obtain $\phi'(x)\le\phi(x)+s$. The maxima therefore agree. The diagonal is zero, and the triangle inequality follows by adding coordinate differences and taking their positive parts. If both directed distances vanish, the first tables agree pointwise and the second tables agree because $A$ determines them. $\square$

**Proposition 69.2.** The old point $z$ gives the tight pair $\iota(z)=(d(-,z),d(z,-))$. For arbitrary $P=(\phi,\psi)$,
$$
 D(\iota(z),P)=\phi(z),\qquad D(P,\iota(z))=\psi(z).
 \tag{69.5}
$$
In particular $D(\iota(z),\iota(w))=d(z,w)$. If the original costs are separated, this is an isometric embedding.

**Proof.** The triangle inequality and the candidate $x=z$ give $A(d(-,z))=d(z,-)$; the candidate $y=z$ likewise gives $B(d(z,-))=d(-,z)$. In general, $\phi=B\psi$ and the triangle inequality give $\phi(x)\le d(x,z)+\phi(z)$: fix $x,z$, compare $d(x,y)-\psi(y)$ with $d(z,y)-\psi(y)$, and then vary $y$. Thus the first-table maximum for $D(\iota(z),P)$ is at most $\phi(z)$ and is attained at $x=z$. The reverse direction is exactly $\psi(z)=(A\phi)(z)$ by the first expression in (69.4). $\square$

## 69.3 The two-point rectangle is not the Cauchy completion

Let $X=\{0,1\}$, $d(0,1)=a$, and $d(1,0)=b$. Writing $\phi=(u,v)$, (69.2) gives $\psi=((b-v)_+,(a-u)_+)$. Applying $B$ clips $u,v$ into $[0,a]$ and $[0,b]$, respectively. Hence
$$
 \mathcal I(X)\cong[0,a]\times[0,b],
 \qquad
 \psi=(b-v,a-u),\qquad
 D((u,v),(u',v'))=\max\{0,u'-u,v'-v\}.
 \tag{69.6}
$$
The old points $0,1$ sit at $(0,b)$ and $(a,0)$. Even when $a=b>0$, the directed rectangle does not become a symmetric metric interval. The Cauchy condition of [Chapter 68](68_cauchy_metric_modules_and_completion.md) asks both travel costs to tend to zero at the same old points. For a finite table it retains only the images of old points (Exercise 69.5).

## Exercises

<div data-mb-exercise="ct-69-1">

**69.1** In (69.6), take $a=3,b=1$ and $\phi=(2,1/2)$. Find $\psi$ and the four costs of travelling between old points and the pair, with their directions labelled.

</div>

<div data-mb-exercise="ct-69-2">

**69.2** Again take $a=3,b=1$. Start with the feasible pair $\phi=(2,2),\ \psi=(2,1)$. Tighten first by “$B$ then $A$”, then restart with “$A$ then $B$”. Compare the outputs and verify both are tight.

</div>

<div data-mb-exercise="ct-69-3">

**69.3** In the same rectangle put $\phi_P=(0,3/4)$ and $\phi_Q=(2,1/4)$. Compute $D(P,Q)$ and $D(Q,P)$, then repeat the computation with the outbound tables and the appropriate coordinate direction.

</div>

<div data-mb-exercise="ct-69-4">

**69.4** Suppose the largest entry of the old cost matrix is $M$. Show both tables of any tight pair lie in $[0,M]$ pointwise, and explain why a singleton $X$ gives exactly one tight pair.

</div>

<div data-mb-exercise="ct-69-5">

**69.5** For any tight pair on finite $X$, prove that $\min_{x\in X}(\phi(x)+\psi(x))=0$ if and only if the pair equals some $\iota(z)$. Bound the two tables separately from the minimizing point without assuming symmetry.

</div>

[Read the solutions to this chapter](SOLUTIONS.md#chapter-69)
