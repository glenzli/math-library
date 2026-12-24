# Chapter 10: Two towers of integers, only one completion

Reducing integers modulo successively larger prime powers gives the familiar completion. A superficially similar construction keeps the same integer group at every level but changes each backward arrow to multiplication by the prime. The two towers put their new information in different degrees. The first gives completion as its compatible elements. The second has no nonzero compatible elements but retains errors that cannot be removed. Writing an error sequence in residue digits identifies that first-degree obstruction exactly.

## 10.1 Compatible residue classes give completion

Fix a prime $p$. At the test level of Volume I let $\underline{\mathbb Z}$ be the condensed object associated to the discrete integers; at a test space $E$ its value is $\operatorname{Cont}(E,\mathbb Z)$. For a topological abelian group $G$ use $\underline G$ for its sheaf of continuous maps. Quotients below are taken in condensed abelian groups, not formed by putting an unspecified topology on an abstract quotient.

Take the residue tower $C_n=\underline{\mathbb Z/p^n\mathbb Z}\ (n\ge0)$ with reduction transitions. Each reduction between finite discrete groups has a section as a map of sets. Therefore, on any test space every continuous map into one level has a continuous lift into the next. A section need not preserve addition to prove surjectivity of the induced homomorphism on evaluations. By the preceding chapter, $R^1\!\varprojlim C=0$.

Define $\mathbb Z_p=\varprojlim_n\mathbb Z/p^n\mathbb Z$ with the inverse-limit topology. At any test space, projecting a continuous map to $\mathbb Z_p$ onto the finite levels gives a compatible family of continuous maps. Conversely, coherent coordinates give a unique set map that is continuous by the initial topology. Thus the inverse limit in condensed abelian groups is

$$
\varprojlim C=\underline{\mathbb Z_p},
\qquad R^1\!\varprojlim C=0.
\tag{10.1}
$$

## 10.2 The multiplication tower moves the information to degree one

**Theorem 10.1.** Let every level of $A$ be $\underline{\mathbb Z}$ and every transition multiplication by $p$. Then

$$
\varprojlim A=0,\qquad
R^1\!\varprojlim A\cong\underline{\mathbb Z_p}/\underline{\mathbb Z}.
\tag{10.2}
$$

**Proof.** In any compatible sequence, the value at each level is pointwise divisible by $p^N$ for every $N$, and hence zero. Now fix a test space $E$ and a sequence of continuous integer-valued functions in the product $P(A)(E)$, denoted $b_n$. Define

$$
\Phi_E(b)=\sum_{n\ge0}p^n b_n\in\operatorname{Cont}(E,\mathbb Z_p).
\tag{10.3}
$$

The sum stabilizes in each finite residue level. These compatible residues determine a unique continuous function. Equivalently, tails lie pointwise in $p^N\mathbb Z_p$, giving uniform convergence. The construction respects restrictions, so defines a condensed morphism. For a continuous $v:E\to\mathbb Z_p$ take its base-$p$ digits. Digit $n$ needs only the finite level $p^{n+1}$, so is a continuous integer-valued function. Their sum in (10.3) gives $v:E\to\mathbb Z_p$, so $\Phi_E$ is surjective.

If $b=d_Ax$, the sum of the first $N$ terms in (10.3) is $x_0-p^Nx_N$. The last term tends to zero, so $\Phi_E(b)=x_0$ is a continuous integer-valued function. Conversely, suppose $a=\Phi_E(b)$ lies in $\operatorname{Cont}(E,\mathbb Z)$ and set

$$
x_N=\frac{a-\sum_{0\le n<N}p^n b_n}{p^N}.
\tag{10.4}
$$

The numerator is pointwise an integer divisible in $\mathbb Z_p$ by $p^N$, hence also divisible by $p^N$ as an ordinary integer. Division from the discrete group $p^N\mathbb Z$ to the discrete group $\mathbb Z$ is continuous, making $x_N$ a continuous integer-valued function. Subtract successive instances of (10.4) to obtain $x_N-px_{N+1}=b_N$. Thus the image of $d_A$ is exactly the errors whose $\Phi_E$ is an ordinary continuous integer-valued function.

Composing $\Phi$ with the projection onto the condensed quotient gives a natural morphism from $Q(A)$ to the quotient. Evaluation on extremally disconnected tests preserves cokernels. The image and kernel calculations show that the morphism evaluates to an isomorphism at each such test, making it an isomorphism of condensed abelian groups by the detection of Volume I. The preceding chapter identifies $Q(A)$ by the two-term calculation, proving (10.2).

At a point, take $b_n$ to be one in the even levels and zero in the odd levels. Its image is $1/(1-p^2)$. The denominator is invertible in $\mathbb Z_p$, but does not divide one in the integers, so the sum is not an ordinary integer. Hence the quotient in (10.2) is nonzero. The completion of the first tower is not the first-degree obstruction of the second: the latter quotients by the changes removable with ordinary integers.

## Exercises

[View this chapter's solutions](SOLUTIONS.md#chapter-10)

<div data-mb-exercise="v4-10-1">

**Exercise 10.1.** Take $p=3$ at the point and give the multiplication tower the sequence $b_n$ with values $2,0,2,0,\ldots$. Find its value in $\mathbb Z_3$ and its class modulo the integers, and decide whether it can be removed.

</div>

<div data-mb-exercise="v4-10-2">

**Exercise 10.2.** Suppose a multiplication tower's error sequence is possibly nonzero only at $n\le N$. Give formulas for all $x_n$ removing it directly, without a digit expansion.

</div>

<div data-mb-exercise="v4-10-3">

**Exercise 10.3.** Let $E$ be a discrete pair. Prescribe zero errors at the first point and errors alternating between one in even levels and zero in odd levels at the second. Write the obstruction class at $E$ and explain why continuous integer-valued functions do not remove it.

</div>

<div data-mb-exercise="v4-10-4">

**Exercise 10.4.** Embed the multiplication tower $A$ into the integer tower $B$ with identity transitions by multiplying levelwise by $p^n$. The quotient is the residue tower $C$. Lift a compatible sequence of residues to integers and calculate the connecting map of Chapter 9 in the quotient $\underline{\mathbb Z_p}/\underline{\mathbb Z}$ using (10.3).

</div>

<div data-mb-exercise="v4-10-5">

**Exercise 10.5.** Replace the discrete integers in each level of the multiplication tower by the finite discrete group $\mathbb Z/m\mathbb Z$, retaining multiplication by $p$ as transition. Compute both inverse limits when $\gcd(p,m)=1$ and when $m=p^r,\ r\ge1$. In the second case give a finite-sum formula removing any error sequence.

</div>
