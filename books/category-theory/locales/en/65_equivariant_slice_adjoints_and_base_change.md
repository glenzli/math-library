# Chapter 65 — Sums, Products, and Base Change over Finite Group Sets

Induction and coinduction from a subgroup can be read as choosing one fiber over a homogeneous space or choosing from all its fibers. A base with several orbits calls for the same operations, fiber by fiber. The pitfalls are deciding which base point is fixed, transporting a section, and checking whether a change of base preserves the relevant fibers. This chapter names those coordinates so that the base-change formulas can be checked directly.

## 65.1 Two ways to transport along the same inverse-image functor

Fix a finite group $G$ and an equivariant map $f:X\to Y$ of finite left $G$-sets. The slice of finite $G$-sets over $X$ has objects given by equivariant maps $p:A\to X$ and morphisms given by equivariant maps commuting with the maps to the base. Write $A_x=p^{-1}(x)$ and $X_y=f^{-1}(y)$. For a map $B\to Y$ viewed as an object over $Y$, the reindexing $f^*B$ is the pullback $X\times_Y B\to X$; at a fixed $x\in X$ its fiber identifies with $B_{f(x)}$.

For an object $A$ over $X$, define $\Sigma_f A$ to be the original set $A$ with map $f\circ p$ to $Y$. Mark the source index $x$ in each of its fibers, and define a second object by products:
$$
 (\Sigma_f A)_y=\coprod_{x\in X_y}A_x,\qquad
 (\Pi_f A)_y=\{s:X_y\to A:p(s(x))=x\ \forall x\in X_y\}.
 \tag{65.1}
$$
The total set of the latter consists of pairs $(y,s)$ with their base point recorded. An element $u\in G$ sends it to $(uy,u\cdot s)$, where
$$
 (u\cdot s)(x')=u\,s(u^{-1}x')\qquad(x'\in X_{uy}).
 \tag{65.2}
$$
Here $s$ is fixed as a section on $X_y$; only after transformation does $x'$ range over the new fiber. Equivariance gives $p(u\,s(u^{-1}x'))=x'$. If $X_y=\varnothing$, the sum fiber is empty and the product fiber has one empty section. At the other extreme, when $X_y$ is nonempty and some $A_x$ is empty, the product fiber is empty.

**Proposition 65.1 (two slice adjoints).** For these finite equivariant maps, $\Sigma_f\dashv f^*\dashv\Pi_f$.

**Proof.** A map $\Sigma_f A\to B$ over $Y$ rewrites uniquely as a map $A\to f^*B$ over $X$. If its original value is $b$, its new value is $(p(a),b)$. Forgetting the first coordinate is the inverse.

On the other side a map $m:X\times_Y B\to A$ over $X$, after fixing $b$ over $y$, gives the section $s_b(x)=m(x,b)$ for $x\in X_y$. Equivariance of $m$ and (65.2) give $s_{ub}=u\cdot s_b$. Thus $b\mapsto(y,s_b)$ is an equivariant map $B\to\Pi_f A$ over $Y$. Conversely, evaluate the section belonging to $b$ to obtain $m(x,b)=s_b(x)$; equation (65.2) gives equivariance again. These constructions are inverse and commute with composition by equivariant maps at both ends. $\square$

## 65.2 Which fibers change under a pullback?

Let $u:Y'\to Y$ be another equivariant map. Put $X'=Y'\times_Y X$, and let $v:X'\to X$ and $f':X'\to Y'$ be the projections. When the base point becomes $y'\in Y'$, the original base point is $u(y')$, and its points in $X'$ are $(y',x)$ with $f(x)=u(y')$. This fiber bijection is the reason base change works.

**Theorem 65.2 (finite equivariant base change).** There are natural isomorphisms
$$
 u^*\Sigma_f A\simeq\Sigma_{f'}v^*A,\qquad
 u^*\Pi_f A\simeq\Pi_{f'}v^*A.
 \tag{65.3}
$$
**Proof.** For fixed $y'$, the sum fiber on the left gives a pair $(x,a)$ with $f(x)=u(y')$ and $a\in A_x$. Send it to the same $a$ with index $(y',x)$ in the sum on the right. For the product, the same fiber bijection gives $s'((y',x))=((y',x),s(x))$. Forget the extra base coordinate to recover the old section. These maps transport base points, indices, and values together under the $G$-action, so they are equivariant, and they commute with maps of $A$. $\square$

The proof uses a bijection on every fiber, not just commutativity of the square. A commutative square covering only some of an old fiber can retain only some of the summands or factors on the right. Neither isomorphism is then assured.

## 65.3 A homogeneous base recovers induction and coinduction

Let $H\le G$ and consider $f:G/H\to\{*\}$. If $p:A\to G/H$, its fiber $T=p^{-1}(H)$ over $H$ is an $H$-set. The map $[g,t]\mapsto gt$ identifies $G\times_H T$ equivariantly with $A$. Its inverse on $gH$ is $a\mapsto[g,g^{-1}a]$; replacing $g$ by $gh$ merely changes the representative of the class. Thus $\Sigma_f A$ is $\operatorname{Ind}_H^G T$ from Chapter 63.

For the product, a section is expressed as $s(gH)=[g,\sigma(g)]$. Independence of representative is exactly the condition
$$
 \sigma(gh)=h^{-1}\sigma(g)\qquad(g\in G,\ h\in H).
$$
Equation (65.2) also turns the action into $(u\cdot\sigma)(g)=\sigma(u^{-1}g)$, so $\Pi_f A$ is the $N_H^G T$ from Chapter 64. Collecting all sections over a base accommodates several orbits and recovers the earlier formulas without requiring one global system of coset representatives.

## Exercises

[See the solutions](SOLUTIONS.md#chapter-65)

<div data-mb-exercise="ct-65-1">

**Exercise 65.1.** Take the unique equivariant map $f:\varnothing\to\{*\}$ and the unique object over the empty set. Compute $\Sigma_f$ and $\Pi_f$ on that object and explain the difference by the two adjunctions.

</div>

<div data-mb-exercise="ct-65-2">

**Exercise 65.2.** Let all group actions be trivial. Take $X=\{a,b,c\}$, $Y=\{0,1\}$, with $f(a)=f(b)=0$ and $f(c)=1$, and let the fibers of $A$ over $a,b,c$ have sizes $1,2,0$. Let both points of $Y'=\{s,t\}$ map to $0$. List the pullback $X'$ and compute the fiber sizes at $s,t$ in both isomorphisms of (65.3).

</div>

<div data-mb-exercise="ct-65-3">

**Exercise 65.3.** With the trivial group, let $f:\{0,1\}\to\{*\}$. Take the top edge of another square to be $\{0\}\hookrightarrow\{0,1\}$ and its bottom edge the identity of the singleton. Explain why it commutes but is not a pullback. If the old fibers $A_0,A_1$ have sizes $2,3$, compute both sides of each base-change comparison and show that neither is an isomorphism.

</div>

<div data-mb-exercise="ct-65-4">

**Exercise 65.4.** Let $G=C_2$ swap the points of $X=\{0,1\}$, and take $A=X\times\{0,1\}\to X$ with $G$ swapping both coordinates. For $f:X\to\{*\}$, compute the sections in $\Pi_f A$ and its $G$-fixed sections. Explain why a fixed section need not use a fixed second coordinate at each position.

</div>

<div data-mb-exercise="ct-65-5">

**Exercise 65.5.** For composable finite equivariant maps $X\xrightarrow{f}Y\xrightarrow{g}Z$, build $\Pi_{gf}A\simeq\Pi_g\Pi_f A$ directly on fibers, including the case of empty intermediate fibers. Explain the analogous regrouping for $\Sigma_{gf}A\simeq\Sigma_g\Sigma_f A$.

</div>
