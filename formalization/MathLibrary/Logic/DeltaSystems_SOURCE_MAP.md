# Δ 系统与有限二值部分函数 ccc 形式化来源

- [稳定锚文稿](../../source-anchors/book-delta-systems/01-delta-systems.md) 与 [独立来源索引](../../source-anchors/book-delta-systems/delta-systems.jsonl)。
- `MathLibrary.Logic.DeltaSystems`：覆盖《逻辑与集合论》第二十五章引理 25.3（有限集合的 Δ 系统）及推论 25.4（Cohen 偏序 ccc），两个源对象、两个锚定声明。Mathlib 的可数性、有限集合与 Zorn 引理是依赖，并非重建对象；检索未发现这两个完整现成定理。
- `delta_system`：真实有限集合族 `Set (Finset α)`，不存在重复成员，推出具有固定有限根的不可数子族。按集合大小分解；固定大小归纳时显式证明删去公共点的操作保持单射且大小减一。仅可数出现各点时改用 Zorn 极大不交子族，严格证明其必不可数，替代原文 ω₁ 递归，结论与原文一致。根与各成员不要求预先给出。
- `cohen_ccc`：任意指标类型 `I`，条件是在 `I × ℕ` 上有限单值的二值图，强关系为反向包含，相容指实际存在共同加强；反链的可数性精确定义 ccc。证明固定支撑和共同根限制图的有限性（通过真实有限乘积的幂集），使用前一引理选取不可数支撑 Δ 系统，再提取根限制一致的不可数族，取两个支撑不同的条件并构造它们的单值有限图并作为共同加强。可数条件族反证未把相容性或共同加强放入假设。
- 原书在模型 M 内部使用这一组合定理；这里验证作为普通集合论定理（在任意集合论环境中）的语义，对所有指标类型成立，不构造或声明 M 的内部满足、泛型扩张、前两条迫使保持定理或后续 CH 结论。
- 固定源修订 `9f0c9e56408130fd65943089b0c48ad719e2cf41`，章文件 SHA-256 与历史独立审核时的该章记录相同。
- 定向复现：在 `formalization` 目录运行 `lake build MathLibrary.Logic.DeltaSystems`、`python3 verify_sources.py --index source-anchors/book-delta-systems/delta-systems.jsonl`。本批不改共享 Lean 聚合或共享来源索引。
