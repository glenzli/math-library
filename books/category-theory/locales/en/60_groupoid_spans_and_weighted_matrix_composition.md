# Chapter 60 — Turning Groupoid Span Composition into Matrix Multiplication

A span of sets gives a matrix: each intermediate object contributes a path from source to target, and joining two paths gives matrix multiplication. For groupoids there are two places to miscount: a matrix entry sums over a weighted fiber, and joining paths requires an isomorphism between the two intermediate objects. We expand the weights, show that they agree exactly, and see why reversing a span gives a weighted adjoint rather than an ordinary transpose.

## 60.1 A column records one source isomorphism class

Use the convention on finite groupoids and the universe from the previous chapter. For a finite groupoid $\mathcal X$, let $V(\mathcal X)$ be the space of rational-valued functions on $\pi_0(\mathcal X)$. Write $a_{\mathcal X}(x)$ for the order of the automorphism group of $x$.

**Definition 60.1.** For a span of finite groupoids $\mathcal X\xleftarrow{p}\mathcal M\xrightarrow{q}\mathcal Y$, define a linear operator $T_{\mathcal M}:V(\mathcal X)\to V(\mathcal Y)$. Its value at the target isomorphism class $[y]$ is obtained from the homotopy fiber of $q$:

$$
(T_{\mathcal M}f)([y])=
\sum_{[m,\beta]\in\pi_0(\mathcal M_y)}
\frac{f([p(m)])}{|\operatorname{Aut}_{\mathcal M_y}(m,\beta)|}.
\tag{60.1}
$$

Postcomposition by an isomorphism between target representatives gives an equivalence of the two fibers without changing $f([p(m)])$, so (60.1) is well-defined. Use source classes for columns and target classes for rows. Decomposing the fiber by intermediate classes as in the previous chapter gives the matrix entry

$$
K_{\mathcal M}(y,x)=a_{\mathcal Y}(y)
\sum_{\substack{[m]\in\pi_0(\mathcal M)\\ {[p(m)]}=[x],\ [q(m)]=[y]}}
\frac{1}{a_{\mathcal M}(m)}.
\tag{60.2}
$$

This formula also shows that an equivalence of middle groupoids together with natural isomorphisms of the two legs preserves the matrix: it preserves intermediate classes, automorphism orders, and endpoint classes. The identity span has identity functors as both legs. Only equal row and column classes contribute, with coefficient $a_{\mathcal X}(x)/a_{\mathcal X}(x)=1$, giving the identity matrix.

## 60.2 Joined paths must specify how their intermediate objects match

Take another span $\mathcal Y\xleftarrow{r}\mathcal N\xrightarrow{s}\mathcal Z$. Its composition with the preceding span has as middle groupoid the homotopy pullback $\mathcal M\times^h_{\mathcal Y}\mathcal N$. Its objects are $(m,n,\eta)$ with $\eta:q(m)\xrightarrow{\sim}r(n)$. An arrow $(m,n,\eta)\to(m',n',\eta')$ consists of the original arrows $u:m\to m'$ and $v:n\to n'$ with $\eta'\circ q(u)=r(v)\circ\eta$. Composition comes from the two factors, and the endpoint functors take $p(m)$ and $s(n)$, respectively.

**Theorem 60.2 (Counting and composition).** For the two spans above,

$$
T_{\mathcal M\times^h_{\mathcal Y}\mathcal N}=T_{\mathcal N}T_{\mathcal M}.
\tag{60.3}
$$

**Proof.** Fix two intermediate classes $[m]$ and $[n]$. Their images in $\mathcal Y$ must have the same class $[y]$, or there is no intermediate isomorphism to choose. When they do, retain a pair of representatives and allow every $\eta$. The resulting full subgroupoid is equivalent to the corresponding part of the pullback: use isomorphisms to return any pair of representatives to the fixed pair and transport the intermediate isomorphism. The group $\operatorname{Aut}_{\mathcal M}(m)\times\operatorname{Aut}_{\mathcal N}(n)$ acts on $\operatorname{Iso}_{\mathcal Y}(q(m),r(n))$, sending $\eta$ to $r(v)\circ\eta\circ q(u)^{-1}$. The set has size $a_{\mathcal Y}(y)$, so the cardinality of this part is

$$
\frac{a_{\mathcal Y}(y)}{a_{\mathcal M}(m)a_{\mathcal N}(n)}.
$$

The pullback consists of finitely many such parts, so it is finite. For fixed input class $[x]$ and output class $[z]$, (60.2) multiplies the cardinality of each contributing part by $a_{\mathcal Z}(z)$ and sums them. Group first by $[y]$; the two remaining sums then separate, giving

$$
K_{\mathcal M\times^h_{\mathcal Y}\mathcal N}(z,x)
=\sum_{[y]\in\pi_0(\mathcal Y)}K_{\mathcal N}(z,y)K_{\mathcal M}(y,x).
$$

This is the matrix form of (60.3). The intermediate automorphism factor comes from the choice of isomorphism, not from a change of matrix basis.

## 60.3 Which adjoint does the reversed span give?

**Proposition 60.3.** Equip the function spaces with the positive-definite bilinear form

$$
\langle f,g\rangle_{\mathcal X}=
\sum_{[x]\in\pi_0(\mathcal X)}\frac{f([x])g([x])}{a_{\mathcal X}(x)}
$$

Swapping the legs of $\mathcal M$ gives the reversed span $\mathcal M^{\mathrm{op}}$. It satisfies $\langle T_{\mathcal M}f,g\rangle_{\mathcal Y}=\langle f,T_{\mathcal M^{\mathrm{op}}}g\rangle_{\mathcal X}$.

**Proof.** Expand the left side using (60.2). The target weight $1/a_{\mathcal Y}(y)$ cancels the factor $a_{\mathcal Y}(y)$ in the entry formula. The result is a sum over the classes of $\mathcal M$, with term $f([p(m)])g([q(m)])/a_{\mathcal M}(m)$. Grouping by source rather than target yields the right side, since the factor $a_{\mathcal X}(x)$ in the reversed entry cancels the source weight.

**Example 60.4.** The source is the discrete pair $x_0,x_1$, and the target is $BC_2$. Take $*\amalg BC_2$ as the middle groupoid with its two components mapping to $x_0$ and $x_1$, respectively. The right leg maps the point component into the target and is the identity on the other component. Equation (60.2) gives $K_{\mathcal M}=(2,1)$, and the reverse matrix is $K_{\mathcal M^{\mathrm{op}}}=(1,1/2)^{\mathsf T}$. Their composition acts on the source by

$$
K_{\mathcal M^{\mathrm{op}}}K_{\mathcal M}
=\begin{pmatrix}2&1\\1&1/2\end{pmatrix}.
$$

The upper-left two comes from the two intermediate isomorphisms available when the point components are joined. The lower-right one-half is the weight left after joining two components with automorphism group of order two. An ordinary transpose would change both entries. We have worked only with finite groupoids and rational-valued functions; summation for infinite groupoids needs further convergence assumptions.

## Exercises

[View the solutions](SOLUTIONS.md#chapter-60)

<div data-mb-exercise="ct-60-1">

**Exercise 60.1.** For discrete finite groupoids, take two spans whose intermediate objects have multiplicity matrices $\begin{pmatrix}1&2\\0&1\end{pmatrix}$ and $\begin{pmatrix}3&1\end{pmatrix}$. Count pairs of paths with matching endpoints, compute the composite matrix, and check (60.3).

</div>

<div data-mb-exercise="ct-60-2">

**Exercise 60.2.** Take the span $*\leftarrow BC_3\to BC_6$ whose right homomorphism sends the generator to $2\pmod6$. Compute the single entry of each forward and reverse matrix, and verify their adjoint relation directly from the weights.

</div>

<div data-mb-exercise="ct-60-3">

**Exercise 60.3.** Let $q:*\to BC_2$ and compose the span $*\xleftarrow{\operatorname{id}}*\xrightarrow{q}BC_2$ with its reverse. Compute the cardinalities of the strict and homotopy pullbacks, and state which agrees with the product of the linear operators.

</div>

<div data-mb-exercise="ct-60-4">

**Exercise 60.4.** Let $h$ be a function on the classes of $\mathcal M$ and $g$ a function on those of $\mathcal Y$. Denote summation by $q_!$ along $q$ via (60.1). Prove $q_!(h\,q^\ast g)=q_!(h)g$ term by term on the fiber, where $h\,q^\ast g$ is pointwise multiplication.

</div>

<div data-mb-exercise="ct-60-5">

**Exercise 60.5.** Use the natural residue maps to form the spans $BC_2\leftarrow BC_6\to BC_3$ and $BC_3\leftarrow BC_{12}\to BC_4$. Find their one-entry matrices, then compute the composite entry directly from the pullback objects and their automorphism groups and compare the product.

</div>
