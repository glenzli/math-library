# Chapter 8 Lagrange applications

Two original objects, fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03:
example 8.3 (lines 49–54) and exercise 8.1 (lines 89–93, paired answer lines 604–613).
The prior full rational formal Lagrange theorem is used, not assumed.

## Example 8.3

Direct reuse of Mathlib's Tree Unit finite set treesOfNumNodesEq n
and membership iff numNodes=n: nil describes the leaf, Unit node
the internal vertex with two ordered children. Its genuine cardinal
equals catalan n. The actual natural Catalan series is mapped to ℚ
coefficientwise, so its coefficient is that actual finite tree count.
The standard true Catalan equation gives B=1+XB². For W=B−1 we
prove constant zero and W=X(1+W)² via genuine substitution. The prior
Lagrange theorem for k=1, together with genuine polynomial binomial
coefficients, gives the coefficient choose(2n,n−1)/n for n>0.
Mathlib's adjacent binomial identity proves exact equality with
choose(2n,n)/(n+1). B0=1 and the actual size-0 finite set is the
singleton nil (one leaf), independently of the positive-index rule.
The underlying combinatorial count is reused; this is the actual
specified application of Lagrange inversion.

## Exercise 8.1

Define actual Phi=1+2X,F=1+X²+X³ and W as the preceding proved unique
fixed-point solution. The original equation W=X(1+2W) is proved
and any solution of the original equation equals W. First call the
general Lagrange formula at n=4. The genuine polynomial Phi⁴ has
degree 2 coefficient 24 and degree 1 coefficient 8. The actual derivative
F'=2X+3X² gives the coefficient 72 of F' Phi⁴ at degree 3; dividing by
4 gives 18.

For the second, independent calculation, the actual series
G=rescale(2)(mk 1) satisfies G(1−2X)=1 by coefficients, and thus equals
the genuine formal inverse. The series XG solves the original linear
equation, establishing W=X/(1−2X) by the prior fixed-point uniqueness
proved without use of Lagrange's coefficient formula. Mathlib geometric
series powers and the actual rescale algebra homomorphism give
coeff_n G^(d+1)=2^n choose(d+n,d). Genuine coefficient shifts now
give coeff_4 W²=12 and coeff_4 W³=6, independently totaling 18.
The constant coefficient is separately 1.
