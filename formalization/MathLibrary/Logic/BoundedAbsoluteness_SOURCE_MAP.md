# 有界集合论公式的绝对性：形式化来源

- [稳定锚文稿](../../source-anchors/book-bounded-absoluteness/01-bounded-absoluteness.md) 与 [独立来源索引](../../source-anchors/book-bounded-absoluteness/bounded-absoluteness.jsonl)。
- `MathLibrary.Logic.BoundedAbsoluteness.bounded_absoluteness` 完整覆盖《逻辑与集合论》第十六章命题 16.1，一个源对象、一个锚定声明。真实对象是 Mathlib 的 `ZFSet` 和该类型上的 `IsTransitive`、成员与等号；未新增任何抽象外部证书假设。
- `Formula` 是有限有界集合论公式的归纳语法，含原子等号和成员关系、逻辑连接词和真假常元、明确区分绑定变元与界集变元的有界全称/存在量词。自由变元的计算尊重每一层词法绑定及重名遮蔽；界集变元在该量词层自由，子式中的绑定名被删除。这里“有界”确指量词取值在一个集合内（Δ₀ 语义），而非 Mathlib ModelTheory 的 `BoundedFormula` 所指绑定变元计数。
- `Realize` 对语法递归实现语义，量词实际取其域中的界集成员。`Ambient` 为无额外域限制的求值；`Relativized` 将每一量词的域限制在 M。`Admissible` 只要求实际自由变元在 M，并不要求赋值所有名字均在 M。原子公式两域求值相同，子式归纳处理全部连接词；每次绑定更新显式证明子式自由参数仍在 M；由真实传递性保证界集的全部元素留在 M，给出两种量词求值的双向蕴涵。空传递集及无自由变元的公式也在定理定义范围。
- Mathlib 已有 `ZFSet.IsTransitive.mem_trans`、有限集合和赋值更新等工具，均直接使用；未发现该完整有界集合论绝对性定理。固定源修订 `757b946c7da2a5a39cd52d1be5bf0136ca08bd32`，章文件 SHA-256 与此前独立核验记录一致。不声称 16.2 有限 Lévy 反射、无界量词、习题或模型论已被形式化。
- 定向复现：`lake build MathLibrary.Logic.BoundedAbsoluteness`；`python3 verify_sources.py --index source-anchors/book-bounded-absoluteness/bounded-absoluteness.jsonl`（在 formalization 目录）。此批不改共享聚合与既有模块。
