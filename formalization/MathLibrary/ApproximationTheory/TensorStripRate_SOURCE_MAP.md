# Approximation theory — Ch.70 exact anisotropic exponential rate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines51–59: actual maximum q and q0, minimum anisotropic exponents; exact binomial finite C and deterministic point-noise rate on the original tensor grid. No repeated count of lines29–49 or exercise2. No shared entry change.

- 51–59 theorem h-1912b4bd1c44b319: 正维真实各向 q_i、最大 q、固定带宽最大 q0 及最小 a_iN_i；精确证 0<q≤q0<1、q=e^{-min_i a_iN_i}，逐因子界与真实有限二项展开给原显式 C，再推真实带噪张量梯形误差 δ+C M exp(−min_i a_iN_i)。 原 C 使用精确 Icc 1 d 的 Nat.choose 二项和，非负幂界以 q≤q0；实际有限 extrema 和正整数各向点数，无隐藏额外假设。复用已验原网格/噪声公式，不重复计数。
