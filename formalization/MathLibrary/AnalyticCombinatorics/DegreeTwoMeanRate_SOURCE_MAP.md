# 练习13.2：真图树二度顶点数均值的二阶展开

固定教材 37c3c1b29ead8fc126872ee508b73188422f7a03，原题86–90、配答 SOLUTIONS.md 831–839、直接上下文7–14。稳定锚 h-7e2417ccb7beae99。

| 原题及配答义务 | 真 Lean 证据 |
| --- | --- |
| 真实 N_1 与二度顶点，真实单点概率和精确均值 | markedDegreeTwoCount_eq, degreeTwo_probability_exact, degreeTwoCount_expectation_exact, degreeTwoRealMean_exact, degreeMarkedN1RealMean_exact |
| 原配答 log 展开及真 O(n^-2) | degreeTwoLogCorrection, degreeTwo_log_error_bound, degreeTwo_log_error_bigO |
| 指数二阶与真定量 O(n^-2) | degreeTwo_log_correction_small, degreeTwo_exp_error_bound, degreeTwo_exp_error_bigO |
| 原均值 np+p/2 O(n^-1) 真实定量及形式渐近 | degreeTwoRealMean_exp_identity, degreeTwoRealMean_rate_bound, degreeTwoRealMean_expansion, degreeMarkedN1RealMean_expansion |

真实实际图树均匀期望、真实有理及实数精确公式、严格 Taylor 余项和显式4、20、25三个误差常数；原题和配答无遗漏，非首项极限冒充精确量级。固定 Lean4.29.1/Mathlib5e932f97，源、配答与公理严格验收见 JSONL。
