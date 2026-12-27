# 有限群上同调的消失与 Sylow 检测

来源：《同调代数》第 17 章 [17.1 节](../../../books/homological-algebra/17_cohomology_transfer_and_double_cosets.md)，推论 17.2（有限群的消失与 Sylow 检测），固定修订 dea445f3a2bc0b0ee7af880891724509c0231dc1 的 27–29 行。章 SHA256 6ab9ff5dd87015618303e32ea1418d1fe81b560540e677e75e8bd87da08fae33 与历史严格审校 laplace-audit-s4-homological-ch13-24-20261227（结果树 a8eb2c963e9919fe82d1f8d7f753b37198a88932）及当前工作树字节完全一致。

[Lean 源码](FiniteGroupCohomologyDetection.lean) · [局部来源索引](FiniteGroupCohomologyDetection_SOURCE_INDEX.jsonl)

## 推论 17.2：三个断言完整证明

- 任意小有限群 G，任意交换系数环 k 以及真正 k 线性 G 表示 A，含原文 k=ℤ。复用前一已独立核验的 [GroupCohomologyTransfer](GroupCohomologyTransfer.lean)（WorkResult 树 031c14bb9e01869f478d6c40ff087030c2c1b1c5）。order_annihilates 对平凡子群应用真实转移公式和 Mathlib 真平凡群正次上同调为零，给真实 groupCohomology A (n+1) 上 |G| 倍恒等态射为零；order_annihilates_class 得任意实际正次类被 |G| 杀死。
- coefficient_multiplication_iso 为任意底层系数群上的乘整数双射造真实 Rep 同构（实际单射和满射，而非要求整数在基环中为单位或基环特征为零）。真实群同调函子的加性和保同构来自实际 cochainsFunctor 与实际 homologyFunctor 的组合；vanishes_of_order_bijective 由前述 |G| 倍映射已为零而又为同构，推出实际 Hⁿ IsZero。
- primarySubgroup 确实是所有被某 p 次幂杀死的实际元素组成的加法子群，不假设整个上同调群有限。sylow_index_coprime_power 复用 Mathlib Sylow 指数不被 p 整除，对任意 s 证明指数与 p^s 互素；coprime_annihilators 用 addOrderOf 的真实整除性质实现两个互素湮没整数强制元素为零。sylow_detects_primary_zero 对真实群上同调元素，用真实限制值为零及实际转移公式，证明第二个整数湮没；sylow_restriction_injective 证明限制在整个 p 主子群上是实际单射，任意度与任意真实投射分解均有效。

该推论复用已有真正转移与 Mathlib 标准基础，不重复统计命题 17.1；未改旧模块、共享入口、教材或题解。所有源索引声明仅依赖标准公理。
