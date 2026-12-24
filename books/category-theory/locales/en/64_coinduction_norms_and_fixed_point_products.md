# Chapter 64 — Coinduction, Norms, and Fixed-Point Products

A point of an induced set chooses one coset and then a point of the fiber over that coset. Choosing a point from every fiber at once gives a very different action. The restriction functor now sits between two adjoints: one assembles a disjoint union of fibers, and the other makes all the choices simultaneously. The fixed-point formula turns the sum into a product, with each factor governed by the stabilizer of one orbit in the base.

## 64.1 Encoding all choices as one function

Continue with a subgroup $H\le G$ of a finite group and a finite left $H$-set $X$. Define coinduction, here also called the set norm, by
$$
 N_H^G X=\{f:G\to X:f(gh)=h^{-1}f(g)\ \forall g\in G,\ \forall h\in H\},
 \qquad (u\cdot f)(g)=f(u^{-1}g).
 \tag{64.1}
$$
The constraint fixes the function $f$ and lets $g,h$ range over their respective groups. In the action formula, $u\in G$ is the acting element, not the variable $h$ in the constraint. Substitution shows that $u\cdot f$ respects the constraint and defines a left action. Choose one representative for each left coset $gH$. The values of $f$ at these representatives are independent; (64.1) determines the rest. Thus $|N_H^G X|=|X|^{[G:H]}$, but the action of $G$ on the coordinates still depends on the action of $H$ on $X$.

**Proposition 64.1 (right adjoint).** For a finite $G$-set $Y$, there is a natural bijection
$$
 \operatorname{Hom}_G(Y,N_H^G X)
 \simeq \operatorname{Hom}_H(\operatorname{Res}_H^G Y,X).
 \tag{64.2}
$$
**Proof.** A $G$-map $F$ gives $y\mapsto F(y)(1)$. For $h\in H$, one has $F(hy)(1)=(h\cdot F(y))(1)=F(y)(h^{-1})=hF(y)(1)$. Conversely, from an $H$-map $\phi$ define $F(y)(g)=\phi(g^{-1}y)$. Its value at $gh$ is $\phi(h^{-1}g^{-1}y)=h^{-1}\phi(g^{-1}y)$, and $F(uy)(g)=F(y)(u^{-1}g)$, so this is a $G$-map to the required set. The constructions are inverse because a $G$-map $F$ satisfies $F(y)(g)=F(g^{-1}y)(1)$. Pre- and postcomposition with equivariant maps commute with these formulas. $\square$

Taking the two coordinates of functions pointwise gives $N_H^G(X\times Y)\simeq N_H^G X\times N_H^G Y$, where both $X,Y$ are $H$-sets, and the singleton maps to the singleton. But disjoint union is not preserved: for $H=1$ and $G=C_2$, independently choosing between two colors at each coset gives four points, not the two obtained by taking the norm of each singleton first.

## 64.2 One factor for each orbit of the base

**Theorem 64.2 (double-coset product formula).** Fix $L\le G$, and choose a representative $g$ for each double coset $LgH\in L\backslash G/H$. Then
$$
 |(N_H^G X)^L|
   =\prod_{LgH\in L\backslash G/H}|X^{H\cap g^{-1}Lg}|.
 \tag{64.3}
$$
**Proof.** A function $f$ is fixed by $L$ exactly when $f(\ell a)=f(a)$ for all $\ell\in L$ and $a\in G$. At the representative $g$ of a double coset, set $x_g=f(g)$. If $\ell g=gh$ with $\ell\in L$ and $h\in H$, the equality of values says that $x_g=h^{-1}x_g$. The elements $h$ arising this way are precisely the subgroup $H\cap g^{-1}Lg$. Thus it must fix $x_g$.

Conversely, choose $x_g\in X^{H\cap g^{-1}Lg}$ at each representative and put $f(\ell gh)=h^{-1}x_g$. If the point has a second expression $\ell'gh'$, then $h'h^{-1}=g^{-1}\ell'^{-1}\ell g$ belongs to $H\cap g^{-1}Lg$ and fixes $x_g$, so the two values coincide. Distinct double cosets are disjoint, so these choices can be made independently. The resulting function satisfies (64.1) and is fixed by $L$. Replacing the representative by $g'=\ell gh$ replaces the subgroup by $h^{-1}(H\cap g^{-1}Lg)h$ and relabels its value as $x_{g'}=h^{-1}x_g$. This bijection preserves the factor's size. $\square$

For $L=G$ there is only one double coset; setting $g=1$ gives $(N_H^G X)^G\simeq X^H$. For $L=1$, each coset contributes a factor of $|X|$, recovering the cardinality formula. Between the two extremes, the factors are indexed by $L$-orbits in $G/H$, not by individual cosets.

## 64.3 How the mixed term arises at index two

**Proposition 64.3 (two colors).** Suppose $[G:H]=2$ and fix $t\in G\setminus H$, so $H$ is normal. For a left $H$-set $Y$, write $Y^{(t)}$ for the same set with $h\in H$ acting through $t^{-1}ht$. Then
$$
 N_H^G(X\amalg Y)\simeq
 N_H^G X\ \amalg\ N_H^G Y\ \amalg\
 \operatorname{Ind}_H^G(X\times Y^{(t)}).
 \tag{64.4}
$$
**Proof.** Use $1,t$ as coset representatives. Functions choosing $X$ in both places or $Y$ in both places form the first two summands. Let $Z$ be the $H$-invariant set of functions choosing $X$ at $1$ and $Y$ at $t$. Under $h\in H$, their two new values are
$$
 (h\cdot f)(1)=h f(1),\qquad
 (h\cdot f)(t)=(t^{-1}ht)f(t),
$$
so $Z\simeq X\times Y^{(t)}$. The remaining mixed set is $tZ$, disjoint from $Z$ because $t$ swaps the two cosets. The map $[g,z]\mapsto gz$ from $G\times_H Z$ is a bijection onto the whole mixed part. This is why the mixed term is an induction, not another norm. $\square$

Equation (64.4) concerns actual finite group actions. One cannot apply the norm to formal differences by an additive extension as one does for induction.

## Exercises

[See the solutions](SOLUTIONS.md#chapter-64)

<div data-mb-exercise="ct-64-1">

**Exercise 64.1.** Take $G=S_3$, $H=\langle(12)\rangle$, and $X=H/1$. Compute the marks of $N_H^G X$ in the order $1,C_2,C_3,G$, then use (61.5) to find its orbit decomposition.

</div>

<div data-mb-exercise="ct-64-2">

**Exercise 64.2.** Let $H=1$ and let $X$ have $n$ points. Show that the $L$-mark of $N_1^G X$ is $n^{[G:L]}$. For $G=C_3$, find the number of free orbits and fixed singletons.

</div>

<div data-mb-exercise="ct-64-3">

**Exercise 64.3.** For $J\le H\le G$ and a finite $J$-set $X$, construct a bijection between $N_J^G X$ and $N_H^G(N_J^H X)$ using functions. State the constraints at both layers and check equivariance.

</div>

<div data-mb-exercise="ct-64-4">

**Exercise 64.4.** Take $G=C_2\times C_2$, let $H$ be the first factor and $K$ the second, and let $D$ be the diagonal subgroup. Decompose $N_H^G(X\amalg Y)$ using (64.4), with $X=H/H$ and $Y=H/1$, then use marks to express every summand as a disjoint union of transitive $G$-sets.

</div>

<div data-mb-exercise="ct-64-5">

**Exercise 64.5.** Given an equivariant surjection $X\to Y$ of finite $H$-sets, prove that $N_H^G X\to N_H^G Y$ is surjective. Give an example where the induced map on $G$-fixed points is not surjective.

</div>
