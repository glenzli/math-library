# Theorem 8.2: Lagrange inversion for arbitrary rational formal power series

One complete original object, at frozen source revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 8 lines 25–47.
The adjacent general Laurent residue change of variable lemma 8.1 is not
claimed complete. No convergence is used.

The genuine Mathlib PowerSeries ℚ substitution, multiplicative inverse
for nonzero constant, actual derivative and finite coefficient convolution
are reused. For arbitrary H,g,A and n, substitution after multiplying
by Xg gives the coefficient identity
coeff_n(H(Xg) A) = ∑_{k=0}^n coeff_k(H) coeff_{n−k}(g^k A).
The omission of larger k follows from the true X^k factor, not a
truncation hypothesis. When g=1/Phi and f=Xg, take A=Phi^(n+1) f'.
The k=n summand has factor 1; for k<n this factor vanishes, since for
m=n−k the factor to extract at degree m is
Phi^m − X Phi^(m−1) Phi', whose degree-m coefficient is zero by the
usual formal derivative power rule. This proves the exact and
unconditional finite-coefficient change formula for arbitrary H.

We show that substitution Xg for nonzero g(0) is injective by strong
induction, using the finite coefficient formula and nonzero diagonal
g(0)^n. The actual equation T=X Phi(T) yields f(T)=X by the substitution
ring homomorphism and inverse identity Phi Phi⁻¹=1. Since T=Xg for
g=Phi(T) with nonzero g(0), substitution T is injective too. Composition
associativity then proves T(f)=X. Use the change formula for H=F(T),
and simplify with this actual inverse. For n>0,
Phi^(n+1) f' = Phi^n − X Phi^(n−1) Phi'.
Leibniz applied to F Phi^n then gives
n coeff_n(F Phi^n) = coeff_(n−1)(F' Phi^n)
                     + n coeff_(n−1)(F Phi^(n−1) Phi').
Combining and dividing by nonzero n proves (8.1) for arbitrary F.
Specializing actual F=X^k gives (8.2), including a zero branch for
k>n. The constant coefficient is separately F(0).

The existence and uniqueness in the original proof are fully checked.
Define actual finite iterates T_0=0 and T_(i+1)=X Phi(T_i).
If two constant-zero series agree through degree j, their substitutions
into any fixed series agree at degree j, by finite coefficients and
convolution/induction in the power. Hence T_i,T_(i+1) agree through i,
and each coefficient stabilizes. PowerSeries.mk of stabilized coefficients
gives a genuine series satisfying the fixed-point equation, with
constant zero. Strong induction on coefficients proves uniqueness.
No inverse composition or fixed-point existence is assumed.
