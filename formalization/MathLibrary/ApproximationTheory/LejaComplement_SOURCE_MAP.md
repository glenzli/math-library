# Approximation theory — Ch.63 prefix complement exact source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Five exact source-object groups including exercises 1–3 (only 63.1–63.2). Actual m-bit reversal, ordered reflection/conjugate isometry, prefix complement product and supremum, exact 2-adic valuation and popcount, joint maximum ratio, derivative and Lagrange bound, finite examples. Ch63.3–4 and exercises4–5 outside this batch; frozen 61/62 dependencies preserved. No shared entry change.

- 5–35 theorem h-e24637d6233ca21f: 真实 m 位二进反转及已冻结无限 Leja 序列的精确 ω 指数，反向排列严格对应旋转共轭等距变换；实际补多项式乘积和最大模。 按最高位拆分递归定义精确 m 位反转并严格证明其上下界及逐位取补；真实复指数与冻结节点递归相合。完整补节点按有限积反射重排，旋转共轭保持距离且为对合，真实 supremum 集合相等，完整乘积与空补节点核验。
- 37–66 theorem h-b90df8c4f51cf98e: 真实前缀与补节点最高模的联合比值精确为 2/2^{v₂(n)}≤2，含完整块 n=N；真实前缀根处导数乘积及 Lagrange 基界。 利用已验证实际位计数和最低一位位置，精确人口计数恒等式；联合指数整理得一般比值，包括 n=N 自动退化为2/N。原乘积求导与真实节点零点评价，逐项结合补多项式界。导数下界和有理基函数不等式在配答3中完整核验。
- 113–117 exercise h-f646ba020cac0375: 真实三位反转列表 [0,4,2,6,1,5,3,7]；所有八个索引的反向节点恒等成立。 实际递归位反转精确有限计算，且冻结真实 Leja 序列每个反向索引均满足 ω⁻¹ 共轭，不是比较无序集合；直接特化主定理的完整量词。
- 119–123 exercise h-357d23864650867c: 真实补多项式最大模为2^{popcount(N−n)}；二进计数恒等式及 n=5,6,7,8 对 N=8 的精确联合比值2,1,2,1/4。 冻结位索引的真实最低一位定义 v₂(n)，严格证明其恰好是整除的最大二幂指数（不是形式假设）。高位取补、奇偶递归从 n 减一的尾零变换，精确计数和联合公式；有限例中实际 sup 精确值。
- 125–129 exercise h-a0ff88bfdf10cd1f: 真实前缀节点处 w_n′ 非零及 |w_n′(e_j)|≥N/||v||_D，圆盘内非节点真实 Lagrange 基模≤2/|z−e_j|。 乘积求导节点处消项，以单位根模为1给精确导数模×补值=N，补点在前缀处非零。用实际正 supremum 上界及精确联合比值，真实 Mathlib Lagrange 基的有理公式给所需不等式。
