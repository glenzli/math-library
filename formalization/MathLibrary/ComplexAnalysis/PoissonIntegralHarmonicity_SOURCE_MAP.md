# Poisson integral normalization and harmonicity (Lemma 11.5)

Exact chapter source lines 72–91 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- Actual angular Poisson kernel and Herglotz–Riesz holomorphic kernel, strict positivity and real-part identity.
- `poissonAngleKernel_mass`: actual normalized integral over [−π,π] equals one; no assumed mass. Direct standard Poisson formula for the constant harmonic function, with verified interval shift.
- `poissonAnalyticKernel_hasDerivAt`: actual derivative of the complex kernel.
- `poissonAnalyticIntegral_differentiable`: actual holomorphic integral of the kernel against real data; uniform local denominator bounds and integrable derivative domination justify differentiation under the integral.
- `poissonAngleIntegral_re`, `poissonAngleIntegral_harmonic`: real-part identity for the actual normalized integral and harmonicity via standard theorem on real parts of analytic functions. Hypothesis is Lebesgue interval integrability, a broader mathematical class than bounded Riemann-integrable data, not an additional restriction. No periodicity or continuity is needed for interior harmonicity.
- Unlike the source proof, this proof uses differentiation under the integral rather than power series as its intermediate route; both stated conclusions are complete.

Validation: strict single pinned module build, exact source and standard-axiom replay of 19 declarations; one source lemma.
