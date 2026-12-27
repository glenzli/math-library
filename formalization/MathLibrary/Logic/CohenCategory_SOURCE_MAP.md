# 泛型序列的 Cantor 空间稠密 Gδ：形式化来源

- [稳定锚文稿](../../source-anchors/book-cohen-category/01-cohen-category.md) 及 [独立来源索引](../../source-anchors/book-cohen-category/cohen-category.jsonl)。
- `MathLibrary.Logic.CohenCategory.cohen_sequences_dense_gdelta` 对应《逻辑与集合论》21.3 源文第35–37行的一个未编号数学结论，并证明其中的任意柱集非空交会与泛型片段等价。不是该节后续乘积泛型结果或习题。原文说的是 Cantor 空间的拓扑稠密 Gδ，不是概率，也不是内部可数枚举。
- 使用第十三批 `CohenReal` 的真实有限部分函数 `Condition`、图包含式加强、严格的有限片段 `Fragment`、泛型滤子及外部稠密要求 `Meets`（验证树 3d91b301987da401676cd1af55c98e7e4f3fbc8f，Lean 文件 SHA-256 acdbdd544bbca5f37b0693f488b29cd673cd6fde2204604a4853e71af94e9874）。需要先或同批发布该依赖，本批不编辑旧模块。Mathlib 有通用积拓扑、Bool 离散拓扑、紧 Hausdorff Baire 等标准结果；未找到实际有限部分函数泛型序列的本定理；不重复通用 Baire 证明。
- `Cylinder` 精确由有限片段谓词定义，证明等于真正积拓扑有限坐标柱集，故开放，且可将条件在域外填 false 证明非空。`RequirementOpen D` 是 D 中全部柱集的并，证明开放；若 D 是条件稠密集，任取非空开集，用实际积拓扑基取一个有限坐标邻域，将其中心的这些坐标视为条件 p，从 D 中加强 p，完整补全所选加强条件便是开集与要求的共同见证，证明稠密。
- 对外部可数旧集合族 𝒟，限制为其稠密成员的子类型（仍可数）；逐项证明 Meets 的集合恰等于各 RequirementOpen 的交。对真实产品拓扑应用 Baire 和 Gδ 定义，得稠密 Gδ；利用实际非空开柱集给任意指定部分函数的完整满足序列。在旧族含坐标要求的局部闭包下，再利用前批已验证的有限片段对应（不需要任何旧实数，取空族）证明这些序列恰好是全部有限片段形成泛型滤子的完整序列。没有将拓扑稠密性、柱集相交、集合相等或泛型存在当假设。
- 固定修订 7e4d45d1f65b872a74bcb72633b08b1decd0b132，章 SHA 与先前独立审核冻结记录一致。没有证明旧模型存在、内部可数性、迫使扩张或乘积泛型。可在 formalization 目录运行 `lake build MathLibrary.Logic.CohenCategory` 与 `python3 verify_sources.py --index source-anchors/book-cohen-category/cohen-category.jsonl`；本批不编辑共享聚合。
