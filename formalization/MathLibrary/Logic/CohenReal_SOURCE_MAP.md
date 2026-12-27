# Cohen 实数的外部对应：形式化来源

- [稳定锚文稿](../../source-anchors/book-cohen-real/01-cohen-real.md) 与 [独立来源索引](../../source-anchors/book-cohen-real/cohen-real.jsonl)。
- `MathLibrary.Logic.CohenReal.cohen_real_correspondence` 证明《逻辑与集合论》第21章定理21.2的外部数学对应：实际有限二进制部分函数的泛型滤子唯一确定其联合序列；联合序列区别于每个旧序列；滤子恰为该序列所有有限片段；满足旧稠密要求的完整序列反向给出泛型滤子。Mathlib 的 `Order.Ideal.idealOfCofinals` 与相应相交定理已直接覆盖序反转后的21.1，故不重复；未找到实际 Cohen 有限部分函数完整对应及排除旧实数的现成定理。
- `Condition` 由有限自然数域与确切的域上 Bool 函数组成，域外无额外伪值。`Holds` 为图的成员关系，`Stronger q p` 恰为 q 扩展 p 的图；`IsFilter` 定义非空、向弱端闭及两元素在滤子中有共同加强，`Dense` 直接量化全部真实条件。`Generic` 遇到指定旧族中的每个实际稠密集。`IsUnion` 逐坐标逐值证明序列函数图与全部滤子成员图之并等价；非仅给任意一条兼容序列。
- `Coordinate n` 与 `Diagonal x` 定义为所需的实际稠密集，分别独立证明稠密；后者选有限域外的新坐标写反位。`generic_union` 利用已有坐标见证构造 c，以滤子有向性证明其他见证取相同值；对角稠密见证证明 c 与每个旧实数不同；`recover_fragments` 对任意片段的整个有限定义域做归纳，合成一个加强，再由弱闭性纳回。反方向以空片段和同一序列在两有限域之并上的限制证实滤子公理，并按假设与所有旧稠密集相交。主定理正反方向、联合唯一性、区别旧序列、恢复所有片段均实际证明。
- 语义边界：原文传递旧模型 M⊨ZFC 提供本题使用的局部事实 D_n∈M、E_x∈M；在 Lean 中直接将这两项局部闭包作为对旧集合族 𝒟 和旧实数族 O 的显式假设，证明比指定可数传递模型更一般的外部对应。未机械编码 M⊨ZFC 本身或推导这些局部闭包；不宣称模型存在、内部 generic 或迫使名称/真值/扩张/相对一致性形式化。本批没有假设某一联合序列、分离旧实数或片段恢复。
- 固定源修订 7e4d45d1f65b872a74bcb72633b08b1decd0b132，章字节 SHA-256 与此前独立审核的冻结记录完全匹配。本批不编辑共享聚合或其他模块。复现：`lake build MathLibrary.Logic.CohenReal`，`python3 verify_sources.py --index source-anchors/book-cohen-real/cohen-real.jsonl`（formalization 目录）。
