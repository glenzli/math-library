# Weierstrass elementary-factor remainder (Lemma 16.5)

Original source lines 56–66 at fixed revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes.

- `weierstrassLogTail`, `weierstrassLogTail_eq`: actual negative infinite Taylor tail beginning at j=p+1. Standard log Taylor series and explicit finite sum shift establish the equality to log(1-w) plus the already-verified elementary exponent.
- `weierstrassElementaryFactor_exp_logTail`: actual E_p equals exp(B_p), using exp_log on 1-w≠0.
- `weierstrassLogTail_bound`, `weierstrassLogTail_norm_le_one`: actual finite Taylor truncation equals the negative elementary exponent. The standard exact Taylor remainder bound gives 2|w|^(p+1)/(p+1)≤1 on the closed half-disk.
- `weierstrassElementaryFactor_remainder_bound`: Mathlib's stronger small-parameter bound 2|B| and 2<exp(1) imply the exact original coefficient 2e/(p+1).

No later infinite-product convergence or zero construction claimed. Strict pinned target 2702/2702; 12 independent standard-axiom declarations including six local declarations.
