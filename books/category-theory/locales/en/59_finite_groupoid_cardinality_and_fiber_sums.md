# Chapter 59 — Why Finite Groupoids Count in Fractions

A permutation can exchange two colorings while fixing two others. Counting equivalence classes discards the difference in their symmetries; counting the original objects mistakes relabelings for new structure. We weight each isomorphism class by the reciprocal of its automorphism group order, derive this weight from a group action, and explain why summation along a functor must keep more than arrows lying strictly over the chosen target.

## 59.1 From labeled objects to weighted isomorphism classes

Fix a Grothendieck universe $\mathcal U$. A groupoid is a category whose morphisms are all invertible. A finite groupoid here is a $\mathcal U$-small groupoid with finite automorphism groups and a finite set $\pi_0(\mathcal G)$ of isomorphism classes; its object set need not itself be finite. Let $\operatorname{Aut}_{\mathcal G}(x)$ denote the automorphism group of $x$ in $\mathcal G$.

**Definition 59.1.** The groupoid cardinality of a finite groupoid $\mathcal G$ is the nonnegative rational number

$$
|\mathcal G|_{\mathrm h}=\sum_{[x]\in\pi_0(\mathcal G)}\frac{1}{|\operatorname{Aut}_{\mathcal G}(x)|}.
\tag{59.1}
$$

Changing the representative of a class conjugates its automorphism group. An equivalence induces a bijection of classes and isomorphisms of automorphism groups, so it preserves (59.1). Disjoint union concatenates the terms, and the product groupoid has pairs of classes with product automorphism groups. Thus cardinality is additive and multiplicative. A finite set viewed as a discrete groupoid has trivial automorphism groups, and (59.1) reduces to ordinary counting. The one-object groupoid $BG$ has automorphism group $G$, so its groupoid cardinality is $1/|G|$, not one.

**Proposition 59.2.** Let a finite group $G$ act on a finite set $S$. The action groupoid $S/\!/G$ has objects $S$; an arrow $s\to t$ is specified by the equation $gs=t$, with the group element $g$ as its label. Its groupoid cardinality is $|S|/|G|$.

**Proof.** Isomorphism classes are orbits, and the automorphism groups are the stabilizers. The contribution of an orbit $O$ is $1/|\operatorname{Stab}_G(s)|=|O|/|G|$, because each fiber of the map $g\mapsto gs$ from the group to the orbit is a coset of the stabilizer. Adding over the orbits gives numerator $|S|$ and common denominator $|G|$.

For example, let $\mathfrak S_2$ exchange two positions. Two-color assignments have three orbits: two monochromatic orbits and one mixed orbit. Their stabilizer orders are two, two, and one, so their total weight is $1/2+1/2+1=2$, just as when the four labeled colorings are divided by two. Counting the orbit set instead would give three.

## 59.2 A fiber object must remember its isomorphism to the target

**Definition 59.3.** For a functor $F:\mathcal X\to\mathcal Y$ of finite groupoids and a target object $y$, the homotopy fiber $\mathcal X_y$ has objects $(x,\alpha)$ with $\alpha:F(x)\xrightarrow{\sim}y$. An arrow $(x,\alpha)\to(x',\alpha')$ is a morphism of $\mathcal X$ such that $\alpha'\circ F(u)=\alpha$, written $u:x\to x'$. Composition is inherited from the source groupoid, so this is a groupoid as well.

**Theorem 59.4 (Summation over finite groupoid fibers).** The homotopy fibers are finite and satisfy

$$
|\mathcal X|_{\mathrm h}
=\sum_{[y]\in\pi_0(\mathcal Y)}
  \frac{|\mathcal X_y|_{\mathrm h}}{|\operatorname{Aut}_{\mathcal Y}(y)|}.
\tag{59.2}
$$

**Proof.** Fix $y$. Each part of the fiber is indexed by a source isomorphism class $[x]$; only classes satisfying $[F(x)]=[y]$ occur. Choose a representative $x$ in one such part. Keeping all fiber objects whose first coordinate is exactly $x$ gives a full subgroupoid. Every $(x',\alpha')$ is isomorphic to one of its objects: choose $u:x'\xrightarrow{\sim}x$ and replace the isomorphism to the target by $\alpha'\circ F(u)^{-1}$. Thus this full subgroupoid is equivalent to the part. It is the action groupoid of the set $\operatorname{Iso}_{\mathcal Y}(F(x),y)$ under $\operatorname{Aut}_{\mathcal X}(x)$, where $v$ sends $\alpha$ to $\alpha\circ F(v)^{-1}$. After choosing one isomorphism to $y$, the set $\operatorname{Iso}_{\mathcal Y}(F(x),y)$ is in bijection with $\operatorname{Aut}_{\mathcal Y}(y)$, so Proposition 59.2 assigns this part cardinality $|\operatorname{Aut}_{\mathcal Y}(y)|/|\operatorname{Aut}_{\mathcal X}(x)|$. The groups, sets, and number of parts are all finite, proving finiteness of the fiber.

Divide each such expression by $|\operatorname{Aut}_{\mathcal Y}(y)|$, then sum over target classes and the source classes above each one. Every source class appears once, with precisely the weight in (59.1), proving (59.2).

**Example 59.5.** Let $h:H\to G$ be a group homomorphism. The homotopy fiber of $Bh:BH\to BG$ over its sole target object is the action groupoid of the set $G$ acted on by $H$ through $g\mapsto gh(v)^{-1}$. Its cardinality is $|G|/|H|$, and the automorphism group of each component is $\ker h$. In particular, the homotopy fiber of $*\to BC_2$ is discrete with two objects, whereas the strict fiber has one. The same source object occurs with two different isomorphisms to the target.

The target isomorphism in a fiber is not merely a label: it supplies the target automorphism factor. The next chapter uses the same counting argument to turn a span of groupoids into a linear operator. For background on groupoid cardinality and linearization, see [Baez, Hoffnung, and Walker, Higher-Dimensional Algebra VII: Groupoidification](https://www.tac.mta.ca/tac/volumes/24/18/24-18abs.html).

## Exercises

[View the solutions](SOLUTIONS.md#chapter-59)

<div data-mb-exercise="ct-59-1">

**Exercise 59.1.** Let $C_2$ act on $\{1,2,3,4\}$ by exchanging one and two and fixing three and four. Compute the groupoid cardinality orbit by orbit and compare it with the number of orbits.

</div>

<div data-mb-exercise="ct-59-2">

**Exercise 59.2.** Take the homomorphism $h:C_6\to C_4$ sending a generator to $2\pmod4$. Determine the components and automorphism groups of the homotopy fiber of $Bh$, and use fiber summation to find the source groupoid cardinality.

</div>

<div data-mb-exercise="ct-59-3">

**Exercise 59.3.** Map $BC_2\amalg *\amalg BC_3$ to $BC_2\amalg BC_3$ by identities on the first and last components and by sending the middle point into the first target component. Compute the two fiber cardinalities and check (59.2).

</div>

<div data-mb-exercise="ct-59-4">

**Exercise 59.4.** Color each of three positions $a$ or $b$, and let $\mathfrak S_3$ permute the positions. List the stabilizers by color multiplicity and compute the groupoid cardinality. With $n$ positions, explain why the binomial theorem sums the contributions.

</div>

<div data-mb-exercise="ct-59-5">

**Exercise 59.5.** Let $\mathcal Y$ be the groupoid with exactly one arrow for each ordered pair of objects in $\{0,1\}$. Consider $F:*\to\mathcal Y$ sending its sole object to $0$. Compare the strict and homotopy fibers at $1$, and explain how this relates to $F:*\to\mathcal Y$ being an equivalence.

</div>
