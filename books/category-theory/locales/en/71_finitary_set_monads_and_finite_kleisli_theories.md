# Chapter 71 — Recovering All Operations from Finite Free Algebras

Each operation in an algebraic theory has finitely many inputs, but a free algebra may have infinitely many generators. If a set monad really uses only finite input data, each element of its infinite free algebra should come from a finite variable list. If two lists give the same element, a larger finite list should also suffice to witness the equality. Both facts do real work here: we first organize finite Kleisli arrows into a finite-product theory, then use finite support to recover the original monad algebras and their maps from its models.

## 71.1 Input slots, output slots, and the direction of substitution

Let $T=(T,\eta,\mu)$ be a monad on sets. It is **finitary** when its underlying functor preserves filtered colimits. Use finite ordinals $n$ as a skeleton of finite sets. Take the full subcategory of its Kleisli category on the finite objects and then take its opposite, denoted $\mathcal L_T$. Thus
$$
\mathcal L_T(n,m)=\operatorname{Set}(m,Tn).
$$
An arrow $n\to m$ is an ordered list of $m$ output terms on the same list of $n$ input variables. If the first table is $t:m\to Tn$ and the next is $u:k\to Tm$, the composite is
$$
\mu_n\,T(t)\,u:k\longrightarrow Tn. \tag{71.1}
$$
It takes each output selected by $u$ and replaces its $m$ inputs with the corresponding entries of $t$. Its identity table is $\eta_n:n\to Tn$, and the monad laws give the composition laws.

Disjoint union of finite sets is still a coproduct in the Kleisli category: a Kleisli map from a disjoint union consists of maps from each summand to the same free target. In the opposite category $n$ is consequently a product of $n$ copies of $1$, and $0$ is terminal. The $i$-th projection $n\to1$ is represented by $\eta_n(i)$, where $i\in n$. We have obtained a finite-product theory without using that $T$ is finitary. That hypothesis will matter when we recover data on infinite sets from finite tables.

## 71.2 Finite tables determine the monad algebra

Take a monad algebra $a:TX\to X$. Given $t\in Tn$ and an input list $x:n\to X$, its value is
$$
\operatorname{ev}_t(x)=a(T(x)(t)). \tag{71.2}
$$
A variable reads the corresponding input by $a\eta_X=\operatorname{id}_X$. For the substitution in (71.1), the table $t:m\to Tn$ gives the intermediate values, while $u\in Tm$ specifies one output. Naturality of multiplication and the algebra law $a\mu_X=aT(a)$ give
$$
a\bigl(T(x)(\mu_n(T(t)(u)))\bigr)
= a\bigl(T(a\circ T(x)\circ t)(u)\bigr).
$$
Thus interpreting $n$ by $X^n$ and computing table entries by (71.2) gives a finite-product-preserving $\mathcal L_T$ model. Conversely, the product comparisons identify the value of any such model at $n$ with $X^n$, where $X$ is its value at $1$. Each $t\in Tn$ gives a value operation, and the projections and composites give exactly the variable and substitution laws.

**Theorem 71.1.** If $T$ is finitary, this construction identifies the category of $T$-algebras with the category of finite-product-preserving set models of $\mathcal L_T$, up to natural isomorphism.

**Proof.** Start with a model and construct $a$. The set $X$ is the filtered colimit of its finite subsets, so each $z\in TX$ can be written $T(x)(t)$ for some $x:n\to X$ and $t\in Tn$. An enumeration of a finite support suffices, including the empty support. Set $a(z)=\operatorname{ev}_t(x)$. We must check independence of representative. First take a finite reindexing $f:n\to m$ and $y:m\to X$. The Kleisli table of variables is exactly $\eta_m f$; substitution into it gives $T(f)(t)$, so the model law says
$$
\operatorname{ev}_t(yf)=\operatorname{ev}_{T(f)(t)}(y). \tag{71.3}
$$
Move each input list to its image as a finite subset, using $f$ to account for repeated inputs. If two representatives coincide in $TX$, the common-stage criterion for filtered colimits makes them equal already on some finite subset containing both supports. Applying (71.3) to the two reindexings makes the model values equal.

The unit law follows from a one-variable projection. For the multiplication law, take $z\in TTX$, represented by a finite table $b:m\to TX$ and $u\in Tm$ with $z=T(b)(u)$. Move the entries of $b$ to a common finite support $x:n\to X$, writing $b=T(x)\circ t$ with $t:m\to Tn$. Then
$$
\mu_X(z)=T(x)(\mu_n(T(t)(u))),
$$
whose model value by substitution first reads the intermediate values $a\circ b$ and then reads $u$, giving $a(T(a)(z))$. Hence $a\mu_X=aT(a)$. The model's original operations are recovered by definition. Starting from an algebra instead recovers its original $a$ on all finite representatives.

Finally, naturality at the projections determines the component at $n$ of a model transformation as the power of its component $h:X\to Y$ at $1$. Naturality at every finite term means precisely that $h$ preserves each finite-term value. By the representative formula this is equivalent to $h$ being a $T$-algebra map. This checks both the models and their maps.

## 71.3 What is lost without finitarity?

The finite and full powerset monads agree on each finite variable set, and in both cases substitution is union. They therefore give the same Kleisli theory on those objects. On an infinite set $X$, however, the full powerset also contains infinite subsets, while all subsets arising on finite supports are finite. The full powerset does not preserve this filtered colimit and cannot be recovered from its finite-term theory by the preceding construction. The issue is whether an individual element has finite support, not whether we can write some list of an infinite set.

## Exercises

<div data-mb-exercise="ct-71-1">

**71.1** For the free monoid monad take the table $(x_3x_1,x_2)$ on three inputs and substitute it into the two-variable word $y_2y_1y_1$. Find the resulting word, and say why the first table has two outputs rather than three.

</div>

<div data-mb-exercise="ct-71-2">

**71.2** In a join-semilattice with bottom $X$, define $a(S)=\bigvee S$ for finite subsets. Verify that this is a finite-powerset algebra and explain why repeated inputs add no new terms to the join.

</div>

<div data-mb-exercise="ct-71-3">

**71.3** In the word monad evaluate the binary word $x_1x_2$ when both inputs are the same element $b$. How does the reindexing $f:2\to1$ express this? Check the two sides of (71.3).

</div>

<div data-mb-exercise="ct-71-4">

**71.4** For an infinite set $X$, prove there is a comparison $\operatorname{colim}_{A\subseteq X,\;|A|<\aleph_0}\mathcal P(A)\to\mathcal P(X)$ and describe its proper image. What changes when the comparison uses $\mathcal P_f$ instead?

</div>

<div data-mb-exercise="ct-71-5">

**71.5** A model transformation has component $h:X\to Y$ on the generator. Use projections to show that all its components are determined, and explain why a given $h$ that fails a single finite-term operation cannot yield a natural transformation.

</div>
