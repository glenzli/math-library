# Chapter 9: Why countable towers have a second limit invariant

An inverse limit retains choices that agree at every level of a backward sequence. But if an error can be prescribed at every level, can all of those errors be removed by changing the choices? That is a different question. This chapter puts compatible elements and unremovable errors in the kernel and cokernel of one difference map. Testing on extremally disconnected objects then gives a concrete computation of derived inverse limits of condensed abelian groups.

## 9.1 The kernel and cokernel of a difference map

Start in an abelian category $\mathcal A$ with enough injectives and exact countable products. The latter means that a countable product of short exact sequences is still short exact. A tower $A$ is an inverse sequence of objects $A_n$ with transition maps $u_n:A_{n+1}\to A_n$. Put $P(A)=\prod_{n\ge0}A_n$ and define the shift difference

$$
d_A:P(A)\longrightarrow P(A),\qquad
(d_A x)_n=x_n-u_n(x_{n+1}).
\tag{9.1}
$$

In a general abelian category the coordinate formula is an identity of projection morphisms. Put $Q(A)=\operatorname{coker}d_A$. A family of arrows from an object into the product factors through $\ker d_A$ precisely when all coordinates are compatible, so $\varprojlim A=\ker d_A$. To remove a prescribed sequence of errors $b$ one must solve $d_Ax=b$. The obstruction is recorded by $Q(A)$.

**Proposition 9.1.** A levelwise short exact sequence $0\to A\to B\to C\to0$ induces a natural six-term exact sequence

$$
0\to\varprojlim A\to\varprojlim B\to\varprojlim C
\xrightarrow{\partial}Q(A)\to Q(B)\to Q(C)\to0.
\tag{9.2}
$$

**Proof.** Arrange the difference maps of the three towers in a commutative diagram. Both rows are short exact by exactness of countable products; the squares commute because tower maps commute with transitions. The snake lemma gives (9.2). For abelian groups the connecting map can be computed as follows: lift a compatible sequence of $C$ to the product of $B$ and apply $d_B$. The result maps to zero in $C$ and so comes from a unique element of the product of $A$. Take its class in $Q(A)$. Changing the lift changes the error by an image of $d_A$.

## 9.2 Why the cokernel is the first derived functor

**Theorem 9.2.** Under these hypotheses, inverse limit on towers has right derived functors, with

$$
R^1\!\varprojlim A\cong Q(A),\qquad
R^j\!\varprojlim A=0\quad(j\ge2).
\tag{9.3}
$$

**Proof.** First the tower category has enough injectives. For an injective object $I$, let $E_i(I)$ be the tower with $I$ at levels $n\ge i$ and zero at lower levels, with identity transitions in its nonzero part. An arrow from a tower to $E_i(I)$ is determined by the arrow at level $i$ into $I$: from higher levels first move to level $i$, and lower levels must map to zero. Thus $E_i(I)$ is the value of the right adjoint to evaluation at level $i$, applied to $I$. Evaluation is exact, making $E_i(I)$ injective. Choose a monomorphism from each $A_i$ into an injective $I_i$, and use them to map the original tower into $\prod_{i\ge0}E_i(I_i)$. At level $i$ the coordinate corresponding to $A_i$ contains that monomorphism. The resulting tower map is levelwise monic. Each factor in the product is injective, and a map into the product is a family of maps into the factors. Extending each of them gives an extension into the product, so the product is injective.

Next embed any tower $A$ in a tower $B(A)$ with split transitions. At level $n$ take $B(A)_n=\prod_{i=0}^nA_i$ and use the projection forgetting the last term. The embedding $A_n\to B(A)_n$ uses the transition maps to earlier levels and the identity on the last term. It is monic and commutes with the projections. If a tower has sections $s_n$ for its transitions, (9.1) has a right inverse: for the projections $b_n$ from the product, define $x_0=0$ and recursively set $x_{n+1}=s_n(x_n-b_n)$. These coordinates jointly define a morphism on the product, which the difference map sends back to the original projections. Thus $Q(B(A))=0$. An injective tower is a retract of its split-transition enlargement, so $Q(A)$ is a retract of zero and is zero.

Finally choose a short exact sequence $0\to A\to I\to C\to0$ with $I$ injective. By (9.2) and $Q(I)=0$, the object $Q(A)$ is the cokernel of $\varprojlim I\to\varprojlim C$, and $Q(C)=0$. The long exact sequence from injective resolutions computes $R^1\!\varprojlim A$ by the same cokernel and computes $R^2\!\varprojlim A$ from $R^1\!\varprojlim C$. They are therefore $Q(A)$ and zero, respectively. Shift along another injective embedding in each higher degree until reaching degree two, already zero. The cokernel comparison comes from natural connecting maps, so (9.3) is a natural isomorphism.

## 9.3 Computing on test objects in condensed abelian groups

Fix the test level of Volume I. At this level the category of condensed abelian groups is a category of abelian sheaves on a small site and has enough injectives. Evaluation at an extremally disconnected test object $E$ is exact and preserves products, and these evaluations jointly detect exactness; see [Volume I, Chapter 8](../volume-1/08_exactness_and_first_ext.md). A product sequence evaluates at every $E$ to an exact product sequence of abelian groups. Hence countable products are exact here. For any tower the evaluation $(R^1\!\varprojlim A)(E)$ is the cokernel of the same difference map evaluated at that test object.

If the transitions are epimorphisms, then at every such $E$ one can successively choose $x_{n+1}$ by solving the recursion $u_n(x_{n+1})=x_n-b_n$, removing any error sequence. Detection by evaluations gives $R^1\!\varprojlim A=0$. This uses the shape of a countable tower; it does not give a higher derived limit vanishing theorem for arbitrary inverse diagrams. For the difference map and homotopy limits in derived categories, see [Stacks Project, Derived limits](https://stacks.math.columbia.edu/tag/08TB).

## Exercises

[View this chapter's solutions](SOLUTIONS.md#chapter-9)

<div data-mb-exercise="v4-9-1">

**Exercise 9.1.** Let every level of a tower be the abelian group $M$ (the same $M$ throughout), with identity transitions. Solve (9.1) directly and compute the ordinary and first derived inverse limits.

</div>

<div data-mb-exercise="v4-9-2">

**Exercise 9.2.** If the level objects are arbitrary but the transitions are all zero, what is the difference map? Compute both inverse limit invariants and explain why they do not depend on whether individual terms are nonzero.

</div>

<div data-mb-exercise="v4-9-3">

**Exercise 9.3.** Embed a tower $A$ in the split tower from the proof of Theorem 9.2. Write the inclusion at level two (starting at zero) and the projection forgetting the last term. Check commutativity coordinate by coordinate and give a section of the projection.

</div>

<div data-mb-exercise="v4-9-4">

**Exercise 9.4.** Suppose all transitions of a condensed abelian group tower are epimorphisms. For fixed extremally disconnected $E$ and a level $m$, prove surjectivity of $(\varprojlim A)(E)\to A_m(E)$. Why does this not require a section of each transition as a condensed morphism?

</div>

<div data-mb-exercise="v4-9-5">

**Exercise 9.5.** Take the integer tower with multiplication by $2$ at every transition. Prescribe $b_n$ to be one in even levels and zero in odd levels. Show that every finite truncation has a solution but the entire error sequence does not. Use the congruences at even cutoffs to reach a contradiction.

</div>
