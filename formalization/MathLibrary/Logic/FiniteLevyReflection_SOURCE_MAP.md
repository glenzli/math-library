# 固定有限公式表的 Lévy 反射：形式化来源

- [稳定锚文稿](../../source-anchors/book-finite-levy-reflection/01-finite-levy-reflection.md) 与 [独立来源索引](../../source-anchors/book-finite-levy-reflection/finite-levy-reflection.jsonl)。
- `MathLibrary.Logic.FiniteLevyReflection.finite_levy_reflection` 完整实现《逻辑与集合论》第十六章定理 16.2 的数学陈述，一个源对象、一个锚定声明。实际集合使用 Mathlib `ZFSet`、`rank` 和 von Neumann `vonNeumann` 层。`Formula n` 使用原文明确的经典完备逻辑基 ¬、∧、∃ 与等号、成员关系，参数上下文为 `Fin n`；`List Packed` 为一个固定有限公式表，允许各公式参数个数不同。`Realize` 在给定域递归求值全部原子和逻辑构造；`Ambient` 与 `Relative` 采用全体集合和层内实际成员域。没有使用未经定义的满足性、反射或见证证书作前提。
- `leastRank` 是见证秩集合的真实序数下确界，`leastRank_witness` 证明当有见证时它由真实见证实现。`bound` 对所有存在子公式用真实有限参数乘积上的最小秩后继取上确界（`Small` 来自实际 V 层和有限参数），再沿公式树、固定有限表合并。`bound_correct` 按结构证明界的见证转移性质。没有为每个参数元组建一个任意见证的选取函数。
- 用严格增长的可数阶段构造最终上确界。`params_at_stage` 对有限参数元组明确选得单轮统一界，`limit_transfer` 证明所有存在子式在最终层的实际见证性质；`reflection_of_transfer` 再按结构归纳证明双向反射，而不是只证明存在见证的单向结论。最终层超过任意给定序数且包含给定 A 的全部元素。
- 此处实现的是源文固定有限表的数学语义及最小见证秩构造。Lean 在外部元语言用有限树递归表达真值，并不宣称在 ZF 内部定义一个统一真谓词；也不推导单个共同层反射所有公式。核检查列出 Lean 的标准公理（含 `Classical.choice`），不能将该列表当成关于 ZF 公理内可证性或选择公理独立性的发表级元证明；源码未跨所有参数选任意见证，遵循原书最小秩方案。Mathlib 已有实际秩、V 层和 Small 的工具；未发现这条完整的有限反射定理。
- 固定教材修订 `a99e7bc2e3f528851348342fc0d1f2149416eae6`，章文件 SHA-256 与先前独立审核记录一致。不重复已释放 16.1，不宣称习题或后续更强反射已形式化。
- 定向复现：`lake build MathLibrary.Logic.FiniteLevyReflection`；`python3 verify_sources.py --index source-anchors/book-finite-levy-reflection/finite-levy-reflection.jsonl`（在 formalization 目录）。
