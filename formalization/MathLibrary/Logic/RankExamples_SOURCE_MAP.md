# 秩、实际 Ackermann 编码及序数上确界：配对习题

- [真实源书域15锚](../../source-anchors/book-logic-and-set-theory/15-rank-examples.md)，[独立固定源索引](../../source-anchors/book-logic-and-set-theory/rank-examples.jsonl)。
- 固定修订 dea445f3a2bc0b0ee7af880891724509c0231dc1；第15章 SHA256 a5e106395c39c5ce755e09d325307f580ac3a2688b5b8a4ec17b18feedd3b3a8；五配对答案聚合 SHA256 21d1bb0cba2b73be7f83f4b5fdd28621cb5b6da417181af6032211e238d95d76，均与独立严格审核冻结字节匹配。只读固定 Git，不读取或改动活动共享答案。
- 复用固定 Mathlib 真 ZFSet 秩、vonNeumann、序数的真ZFSet表示、有限层基数、有限数集二进制等价 Finset.equivBitIndices、Cantor–Bernstein。Mathlib 中未发现现成实际遗传有限 ZFSet 的 Ackermann 递归编码或这一组精确配对习题；已存在一般 rank_powerset、rank_pair 等、union rank inequalities、vonNeumann/rank 对应等标准结果不重复实现。此模块只依赖 Mathlib，不依赖其他仓库自定义模块。
- 15.3：真实并集逐成员秩界给秩≤成员秩上确界，反向各成员是并集子集且秩单调，得精确等式。后继情形所有成员秩≤β，β<rank x 由 lt_rank_iff 给出一实际成员秩≥β，故并秩 β。非零极限情形直接用 Mathlib 标准实际并秩两不等式及极限中更小序数后继仍小，得到真等式。 
- 15.4：实际 HF 类型直接是 Mathlib 真 Vω 的成员。真实 x 秩是自然数 n，所以其真实成员集包含有限 V_n，真 Fintype；实际 Vω 传递使子成员可在同域递归，良基关系选择真序数秩。定义实际 ackermannCode x 为所有实际成员指数幂和，真实递归下降及展开等式通过内核。对两真实集合秩最大值良基归纳：两边各自成员代码无重复，真实和等于各自代码的 Finset 的二进制幂和，Mathlib 二进制展开逆等价的单射性得真代码 Finset 相等。实际每一成员匹配另一边相同代码成员，较小秩归纳给真相等，实际外延性给集合相等。真有限序数成员在 Vω 的反向注入及 Mathlib Embedding.antisymm 得真实类型等价。没有使用可数个有限集合的并可数的引理或假设编码为单射；外部 Lean 的标准公理检查不声称形式化全部内部 ZF 或无选择。
- 15.5：每个成员若是真序数可由其 rank.toZFSet 精确恢复，真实 rank A 等于成员后继秩的上确界。若最大值 o 存在，实际最大成员给两上界达到；若无最大，任一成员秩的后继不超更大成员秩，故 rank 与真实 Sup 相等。空集两者0；若真实集合包含全部序数，真实 Sup 的后继也在集合中，导致反上界矛盾。
- 三个完整实际配对题、三个独立锚定证明。15.1/15.2 主要是已存在 Mathlib 标准层及秩公式，此批不再实现也不计为本批证明。实际书域15唯一页；不改旧批、共享聚合。复现 lake build MathLibrary.Logic.RankExamples 和 python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/rank-examples.jsonl。
