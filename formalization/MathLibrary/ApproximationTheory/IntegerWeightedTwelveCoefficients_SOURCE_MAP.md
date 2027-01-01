# Approximation theory — Ch.77 weights (1,2), actual coefficient closed form

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 97–108 only.

- 97–108 theorem h-1c5f994a5f05c820: 具体权重(1,2)的实际合并系数生成函数消去1−z、展开真实v_j，偶数有限和与闭式、奇数半倍公式。 实际iW12:Fin 2→ℕ为(1,2)，gcd=1。从已验证真实iCSeries iW12 的一般生成函数消掉(1−X)因子，得到(1−X²)/[(1−X/2)(1−X²/2)]的实际形式幂级数恒等式；与已验证一维展开gV的精确乘积等价，系数比较得到实际逐项递推、奇数系数半倍与偶数递推，并归纳得到真实闭式3·4^(−k)−2·2^(−k)和有限和4^(−k)(1−Σ_{j=1}^k 2^j)。未改用自定义代理序列、未假定待证系数；仅原文L97–108，不计后续符号、绝对和、首项渐近。
