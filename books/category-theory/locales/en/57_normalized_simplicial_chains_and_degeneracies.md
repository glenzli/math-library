# Chapter 57 — Normalized Simplicial Chains and Degeneracies

The degree-$n$ group of a simplicial object contains repeated records of lower degrees. For abelian groups these repetitions form a subgroup. We will find a natural complement using kernels of face maps, rather than choosing representatives by hand. The decomposition also assigns each discarded summand to a specific surjection. That extra information makes reconstruction possible in the next chapter.

## 57.1 Two chain complexes for a simplicial abelian group

Use the universes $\omega\in\mathcal U\in\mathcal V\in\mathcal W$ from [Appendix A](A_universes_and_size.md). Let $\mathbf{Ab}_{\mathcal U}$ be the category of abelian groups with $\mathcal U$-small underlying sets. The simplex category $\Delta$ is $\mathcal U$-small. The functor category used below is $\mathcal V$-small and locally $\mathcal U$-small, not $\mathcal U$-small.

**Definition 57.1.** A simplicial abelian group is a functor $X:\Delta^{\operatorname{op}}\to\mathbf{Ab}_{\mathcal U}$. Its morphisms are natural transformations. Write $X_n=X([n])$. For the cofaces $\delta^i$ and codegeneracies $\sigma^i$ of [Appendix B](B_simplex_category_and_nerve_details.md), put $d_i=X(\delta^i)$ and $s_i=X(\sigma^i)$. We use these symbols only in degrees where the indicated maps and compositions are defined.

Set $C_n^{\mathrm{all}}(X)=X_n$ and $\partial_n^{\mathrm{alt}}=\sum_{i=0}^n(-1)^i d_i$, with zero differential for $n=0$. By $d_i d_j=d_{j-1}d_i$ for $i<j$, the two terms in the square with this composite have signs $(-1)^{i+j}$ and $(-1)^{j-1+i}$ and cancel. Define
$$
C_n^{\mathrm{nor}}(X)=\bigcap_{i=1}^n\ker(d_i:X_n\to X_{n-1}),
\qquad \partial_n^{\mathrm{nor}}=d_0\quad(n\ge1).
\tag{57.1}
$$
The empty intersection is $X_0$. For $i\ge1$, $d_i d_0=d_0d_{i+1}$, so $d_0$ preserves the normalized groups. Also $d_0d_0=d_0d_1$, which vanishes on the normalized groups. The alternating differential restricts to $d_0$, making (57.1) a natural subcomplex. This is the convention that keeps face zero; a formula using the last face needs its own sign convention.

## 57.2 A separate summand for every surjection

In degree $n$, put $D_n(X)=\sum_{j=0}^{n-1}\operatorname{im}(s_j:X_{n-1}\to X_n)$, the degenerate subgroup, and set $D_0(X)=0$.

**Theorem 57.2.** There is a natural isomorphism
$$
\bigoplus_{\pi:[n]\twoheadrightarrow[k]} C_k^{\mathrm{nor}}(X)
\xrightarrow{\ \cong\ } X_n,\qquad
(x_\pi)_\pi\longmapsto\sum_\pi X(\pi)(x_\pi).
\tag{57.2}
$$
The indices range over all order-preserving surjections in $\Delta$, with $k$ varying with $\pi$. The identity summand is the normalized group; the direct sum of all the other summands is $D_n(X)$.

**Proof.** Let $E_{n,j}=\bigcap_{i=j+1}^n\ker d_i$ for $0\le j\le n$. Thus $E_{n,0}=C_n^{\mathrm{nor}}(X)$ and $E_{n,n}=X_n$. For $1\le j\le n$, the map $d_j$ sends $E_{n,j}$ into $E_{n-1,j-1}$: for $i\ge j$ the right side of $d_id_j=d_jd_{i+1}$ vanishes on $E_{n,j}$. Its section is $s_{j-1}$, since $d_j s_{j-1}=\operatorname{id}$. For $i>j$ the identity $d_i s_{j-1}=s_{j-1}d_{i-1}$ shows that the section lands in $E_{n,j}$: the right side vanishes on $E_{n-1,j-1}$ because $i-1\ge j$. The kernel of $d_j$ on this group is $E_{n,j-1}$. Consequently
$$
E_{n,j}=E_{n,j-1}\oplus s_{j-1}E_{n-1,j-1}.
$$
Repeatedly expanding this splitting gives the summands $s_{i_q}\cdots s_{i_1}C_{n-q}^{\mathrm{nor}}(X)$ with $0\le i_1<\cdots<i_q<n$, including the empty string. At each expansion the inner index has a strictly smaller upper bound than the last outer index, and each such string determines one path through the splittings. By the normal form of Appendix B, the string corresponds to the single surjection $\pi$ identifying $i_a,i_a+1$ for $1\le a\le q$. The resulting direct sum is (57.2), and the maps $X(\pi)$ commute with morphisms of simplicial abelian groups.

Every nonidentity summand lands in the image of some degeneracy $s_j$, and hence in $D_n(X)$. Conversely, expand the input of $s_j$ in degree $n-1$ by (57.2). Every resulting composite is indexed by $\pi\circ\sigma^j$, a nonidentity surjection. Thus the nonidentity summands make up $D_n(X)$. In particular, when the normalized groups are finite-rank free, degree $n$ contains $\binom nk$ copies of $C_k^{\mathrm{nor}}$: choose the $n-k$ collapsed adjacent positions from the $n$ possible positions.

## 57.3 Degeneracies do not add homology

**Proposition 57.3.** $D_\bullet(X)$ is an acyclic subcomplex of $C^{\mathrm{all}}(X)$, and there is a natural splitting of complexes
$$
C^{\mathrm{all}}(X)=C^{\mathrm{nor}}(X)\oplus D_\bullet(X).
$$

**Proof.** In $\partial^{\mathrm{alt}}s_j$ the terms with faces $j,j+1$ cancel. The other terms carry $s_{j-1}$ or $s_j$ after applying the simplicial identities. In particular $F_pD_n=\sum_{0\le j\le p,\ j<n}\operatorname{im}s_j$ is a filtration by subcomplexes; set $F_{-1}D=0$. On $F_pD/F_{p-1}D$ use $(-1)^p s_p$ as a map raising degree. All degrees $\le p$ of the quotient are zero. The identity $s_ps_j=s_js_{p-1}$ for $j<p$ makes the map well defined on the quotient.

For $n\ge p+1$, compute modulo $F_{p-1}$:
$$
(\partial^{\mathrm{alt}}s_p+s_p\partial^{\mathrm{alt}})(v)
\equiv \sum_{j=0}^{p}(-1)^j s_p d_jv.
$$
Indeed, the faces of $\partial^{\mathrm{alt}}s_p$ earlier than $p$ carry $s_{p-1}$. The middle faces cancel, and the later ones cancel the terms $j>p$ from $s_p\partial^{\mathrm{alt}}$. Choose a representative $v=s_px$ of a coset. Terms with $j<p$ again have an earlier degeneracy, since $d_js_p=s_{p-1}d_j$; for $j=p$, the identity $d_ps_p=\operatorname{id}$ leaves $(-1)^p v$. The factor $(-1)^p$ thus gives the required contracting homotopy. The long exact homology sequences of consecutive filtration stages show that each $F_pD$ is acyclic. A degenerate cycle already lies in a finite stage indexed by some $p$ and hence is a boundary. The chain splitting follows from (57.2) and the fact that both parts are subcomplexes.

Normalization therefore preserves homology, but the stronger statement for the [next chapter](58_dold_kan_by_surjection_summands.md) is the identification of all discarded summands. See also the [Stacks Project discussion of simplicial objects and chain complexes](https://stacks.math.columbia.edu/tag/0194), with attention to the chosen face convention.

## Exercises

[See this chapter's solutions](SOLUTIONS.md#chapter-57)

<div data-mb-exercise="ct-57-1">

**Exercise 57.1.** In degree two, write the projection that first removes the remainder detected by $d_2$ and then the one detected by $d_1$. Check that it kills $s_0X_1$ and $s_1X_1$.

</div>

<div data-mb-exercise="ct-57-2">

**Exercise 57.2.** Write all eight summands in (57.2) for $n=3$, and identify the surjection for $s_2s_0C^{\mathrm{nor}}_1(X)$.

</div>

<div data-mb-exercise="ct-57-3">

**Exercise 57.3.** Compute both differentials and their homology for the constant simplicial abelian group on $G$.

</div>

<div data-mb-exercise="ct-57-4">

**Exercise 57.4.** Put $X=\mathbb Z[\Delta^1]$, the degreewise free abelian group on the simplices of $\Delta^1$. Compute its normalized groups and differential in degrees zero and one, and compute the homology. Is the nonconstant edge $e$ already in $\ker d_1$?

</div>

<div data-mb-exercise="ct-57-5">

**Exercise 57.5.** Prove that a degreewise short exact sequence of simplicial abelian groups yields a degreewise short exact sequence of normalized complexes. Explain how to lift a normalized element across the surjection.

</div>
