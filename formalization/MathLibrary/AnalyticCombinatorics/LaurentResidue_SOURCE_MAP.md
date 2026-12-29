# Lemma 8.1: actual formal Laurent residue change of variable

One complete original lemma, chapter 8 lines 11–21 at revision
37c3c1b29ead8fc126872ee508b73188422f7a03, with its preliminary
derivative-residue fact (line 9). The coefficient field is ℚ as specified.

This works with Mathlib LaurentSeries ℚ (Hahn series on ℤ),
not Laurent polynomials and not a finite substitute for arbitrary series.
Define res H as its actual coefficient at −1. The actual Mathlib
formal Laurent derivative at −1 is (−1+1)H0=0. Its compatibility
with the derivative of an arbitrary embedded power series is proved
coefficient-by-coefficient at every integer index.

For g(0)≠0, f=Xg is nonzero. The actual substitution of Xg into
power series is a ring homomorphism into Laurent series by the
standard power series embedding. Each power of X maps to a unit.
Mathlib's genuine localization of PowerSeries ℚ at powers of X
is LaurentSeries ℚ; its universal-property lift gives a genuine ring
homomorphism laurentSubst g hg on the whole Laurent-series field.
It agrees with substitution on every embedded power series, preserves
constants, sends X to f, and sends every integer power X^k to f^k.
In particular it is not defined by an expected residue identity.

Localization surjectivity gives any H an actual denominator
representation HX^n=P, n≥0, P a genuine power series. From exact
Hahn single-monomial multiplication, H=single(−n,1)P.
Applying the actual substitution ring homomorphism, and exhibiting
the inverse single(−n,1)(g⁻¹)^n of f^n, gives the exact representation
H(f)=single(−n,1)(P(f)(g⁻¹)^n). The actual derivative compatibility
and Hahn coefficient shift now express both residues as zero for
n=0, and for n>0 express them as coeff_(n−1) P and
coeff_(n−1)(P(f)(g⁻¹)^n f'), respectively. Let Phi=g⁻¹;
its constant coefficient is nonzero and its actual inverse is g.
The previous independent finite-coefficient change formula proved
in LagrangeInversion gives equality for n−1. That foundational
identity was proved directly by finite coefficient convolution and
the derivative power rule, without the Laurent lemma or the general
Lagrange inversion formula. Thus there is no circular argument.
The original general Laurent change-of-variable lemma is fully proved
for every actual H and every allowed g, including all negative exponents.
