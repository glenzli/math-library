# Chapter 66 — Distributing a Product When Each Factor Carries Choices

Ordinary distributivity expands $(a+b)(c+d)$ into four possible choices. If every factor instead has its own set of choices, and a group acts, four integers no longer tell the whole story: the group can exchange choices. For a full expansion, first make sections into a new base, and then take a product over each section. An exponential diagram separates these two layers of data.

## 66.1 Sections become new base points

Work with finite $G$-set slices as in Chapter 65. Let $A\xrightarrow{p}X\xrightarrow{f}Y$ be composable equivariant maps, and let $t:Z\to A$ be an object over $A$. View $p:A\to X$ as an object over $X$, and form its dependent product:
$$
 B=\Pi_f A,\qquad q:B\to Y,\qquad E=X\times_Y B .
 \tag{66.1}
$$
Thus $b\in B$ records a base point $y=q(b)$ and a section $s_b:X_y\to A$. Let $\pi:E\to B$ be the second projection and define evaluation by $e:E\to A$, $e(x,b)=s_b(x)$. Membership $(x,b)\in E$ ensures $f(x)=q(b)$. Since $s_b$ is a section, $p(e(x,b))=x$. Transporting a section by $G$ gives $s_{ub}(ux)=u\,s_b(x)$, so $e$ is equivariant. Evaluation together with this pullback is called an exponential diagram.

**Theorem 66.1 (finite equivariant dependent distributivity).** For every object $Z$ over $A$, there is a natural isomorphism over $Y$:
$$
 \Pi_f\Sigma_p Z\simeq\Sigma_q\Pi_\pi e^*Z.
 \tag{66.2}
$$

**Proof.** Fix $y\in Y$. An element on the left chooses, for each $x\in X_y$, an element $z_x\in Z$ with $p(t(z_x))=x$. With those choices fixed, put $s_b(x)=t(z_x)$ to obtain $b=(y,s_b)\in B_y$. The inner product on the right for this $b$ chooses $z_x$ at each $(x,b)\in E$, subject to $t(z_x)=e(x,b)=s_b(x)$. The original $z_x$ satisfy precisely these conditions. The outer sum keeps the chosen $b$ as a tag.

Conversely, from $b$ and the lifts $z_x$ forget the separately written tag $b$ and keep the choices at each $x$. This is an element on the left. Recomputing its section recovers the same $b$, so the constructions are inverse. An element of $G$ changing $y$ also transports indices $x$ and values $z_x$; equivariance of $t(z_x)$ makes the bijection equivariant. Maps of $Z$ act on values pointwise and commute with the bijection. If $X_y$ is empty, each side has one empty choice and no extra term is needed. $\square$

At a base point $y$ the tagged-set interpretation is
$$
 \prod_{x\in X_y}\ \coprod_{a\in A_x}Z_a
 \ \simeq\
 \coprod_{s\in\prod_{x\in X_y}A_x}\ \prod_{x\in X_y} Z_{s(x)}.
 \tag{66.3}
$$
Each product on the right depends on the outer $s$. Merely computing fiber cardinalities loses how sections transport; an equality of cardinalities cannot replace (66.2).

## 66.2 Mixed choices can form entire orbits

Let $G=C_3$, with the left regular action on $X=G$, and let $f:X\to\{*\}$. At each position choose from a set $S$ or a set $T$, with trivial group action on both $S,T$. All choices form $(S\amalg T)^X$ with the cyclic permutation of positions. Use (66.2) to record the color chosen at each position first. The all-$S$ and all-$T$ patterns are each fixed and give $S^X$ and $T^X$, respectively.

There are three patterns with just one position colored $T$, forming one free orbit. Fixing one of these patterns leaves $|S|^2|T|$ choices of values. Its stabilizer is trivial, so each such choice represents exactly one free $G$-orbit in the total choice set. Similarly the patterns with two positions colored $T$ yield $|S||T|^2$ free orbits. Neither mixed part has a whole-group fixed point. This generalizes the index-two mixed term of Chapter 64 and shows why the orbits of mixed terms are not determined by plain cardinalities.

## Exercises

[See the solutions](SOLUTIONS.md#chapter-66)

<div data-mb-exercise="ct-66-1">

**Exercise 66.1.** With the trivial group, let a given $y$ have two positions, each with two tags. The tags at the two positions respectively have $2,3$ and $5,7$ possible values. List the four sections and the product size under each, then check the two total cardinalities.

</div>

<div data-mb-exercise="ct-66-2">

**Exercise 66.2.** Explain the size of both sides of (66.2) when $X_y$ is empty. Then suppose $X_y$ has one position but $A$ has no tags over it. Finally, if tags do exist but some $Z_a$ is empty, identify exactly which terms disappear on the right.

</div>

<div data-mb-exercise="ct-66-3">

**Exercise 66.3.** For the $C_3$ two-color model, let $|S|=2$ and $|T|=1$. Compute separately the fixed points and free orbits in the monochromatic parts, and the free orbits in the mixed parts; check the total size.

</div>

<div data-mb-exercise="ct-66-4">

**Exercise 66.4.** Fix a base point $y$ fixed by $G$. Prove that the $G$-fixed points of $B_y$ in (66.1) are exactly the $G$-equivariant sections of $p$ over $X_y$. Let $C_2$ swap two positions and let $A=X\times S$ with trivial action on the nonempty set $S$. Explain why multiplying over only $X_y^G$ is wrong for the fixed-point count (take $|S|>1$).

</div>

<div data-mb-exercise="ct-66-5">

**Exercise 66.5.** For ordinary finite sets let $P(T)=\coprod_{i\in I}T^{E_i}$ and $Q(T)=\coprod_{j\in J}T^{F_j}$. Expand $Q(P(T))$ into a form $\coprod_b T^{R_b}$, explicitly describing the new shape $b$ and its position set $R_b$.

</div>
