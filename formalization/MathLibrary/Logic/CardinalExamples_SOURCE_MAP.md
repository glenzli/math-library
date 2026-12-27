# 双向注入具体轨道、实际 Hartogs 边界及可数序数列：形式化来源

- [实际源书域14锚](../../source-anchors/book-logic-and-set-theory/14-cardinal-examples.md) 与 [独立源索引](../../source-anchors/book-logic-and-set-theory/cardinal-examples.jsonl)。
- 固定修订 dea445f3a2bc0b0ee7af880891724509c0231dc1，第14章 SHA256 99826c0e8e242f111fed4fcb648b9355f07e67bc41c6e11d4c63ec1133d865bb，五配对答案聚合 SHA256 e6719a3c995a0dce3ae01b001ecaeedb67a3bc64749aa24c46616af7851e4b66；均精确匹配严格独立审核。仅固定 Git 原文，不读活动共享答案。
- 直接复用 Mathlib 自然数奇偶、素数幂整除及奇部分解、实际嵌入/基数/序数代表、真正 ZFSet 序数成员刻度、Nat.find、Countable 与 ℕ² 可数。无自定义仓库依赖。未发现这一组具体轨道、实际 Hartogs ZFSet 成员刻度及给定族的首索引编码的现成组合；不重复实现 Mathlib 现成一般 CSB、基延拓或右逆原理。
- 14.1：定义实际 A0=全集去 2b 的像，A_(k+1)=2a+2 的真像；逐 k 归纳精确 n+2=2^k*m、m奇且≥3。借真实素数幂整除及奇部分解，W iff n+2 非2幂；补集元素实偶，真实 2b 属 W 当且仅当存在前支 a∈W 且 a+1=b。真 h 按 W 分支 n+1 与 n/2，逐同支注入与跨支矛盾，且前支不命中b时补集输入2b命中，故实际双射。闭式及精确0至7输出均核验。
- 14.2：外部标准 Mathlib 真基数模型中定义 h(A)=(succ A.card).ord，将序数 o 的真集合成员类型基数与 o.card 对应，借真初始序数最小性及基数序/嵌入存在等价，证精确 o<h(A) 当且仅当 o 的真正 ZFSet 成员类型可注入 A；实际 h(A).toZFSet 成员等价序数且有嵌入，因此自身不能嵌入 A。有限基数 n 的后继与初始序数标准等式给 n+1，空1，等势真基数相同保持。不是独立 ZF 内部无选择 Hartogs 构造的证明，未据此声称不依赖选择。
- 14.3：外部 Mathlib 真 ω 的基数 ℵ₀，故 h(ω) 边界严格下方恰可数真实序数类型且边界不可数。真空集可数；对真正后继序数成员，实际旧元素 e(x)+1、新元素0构造实际注入进ℕ，证明边界非零极限。对 a_n 严格小于边界，后继仍小于边界，实际为每个 n 同时 Classical.choice 取实际注入族，这就是原题所说额外的同时选择步骤。另封装给定该族时的实际构造，真实 β=sup succ a_n 中任一成员有至少一个包含它的后继层，通过 Nat.find 证明第一索引的真成员与最小性；首索引和该层真实注入组成 β 到 ℕ² 的真实嵌入，得到 β 可数，严格高于 a_n 且低于边界。不直接调用现成 iSup_sequence_lt_omega_one 作为整个题解。
- 三个实际配对的外部数学结论和3内核锚声明。14.4/14.5 为 Mathlib 现成标准主题，本批不计；并非形式化独立无选择ZF内部公理系统。实际书域14唯一；不改旧批/共享聚合。复现：formalization 内 lake build MathLibrary.Logic.CardinalExamples 和 python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/cardinal-examples.jsonl。
