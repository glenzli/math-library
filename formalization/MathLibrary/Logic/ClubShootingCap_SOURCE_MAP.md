# 定制封顶的真实末端条件融合：形式化来源

- [稳定锚文稿](../../source-anchors/book-club-shooting-cap/01-club-shooting-cap.md) 与 [独立来源索引](../../source-anchors/book-club-shooting-cap/club-shooting-cap.jsonl)。
- `MathLibrary.Logic.ClubShootingCap.capped_dense_open_intersection` 对应固定来源27.3第29–33行的外部实际封顶组合子对象。直接复用此前独立完成的 ClubShootingUnion.Condition/EndExt/ClosedBelow/DenseOn（冻结树 dc2068fa631fa9f1a19c925d2c332c68ff0da1ee），同一实际序数截止θ、真可数闭有界条件、非空最大元与真实末端延长，不重写27.2泛型闭无界并集。Mathlib Set.countable_iUnion、序数三歧性、自然数归纳/递归等直接复用；未发现此封顶的真实初段证明及局部小族稠密开交构造的现成 Mathlib 定理。
- `end_of_le` 由实际末端包含和成员初段关系证明真传递性、反身性与下降链任两项之间加强。 `chain_initial` 对任给项 p_n 的实际成员 a，链并集中任何 b≤a 来自某项 p_m；若 m≤n 由包含得入原项，若 n≤m 由实际初段保护得入原项。故确切真实初段不变，而非只证明 subset。
- `capCondition` 精确源 q=∪p_n∪{δ}。假定真实δ∈S、δ<θ，每项严格在δ下方且真实链并在δ下共尾。countable_iUnion 加一点给实际可数，全部仍在 S 与θ下，最大元确为δ。对真实非零极限点λ<θ分三种：λ<δ，选某项的实际 a>λ，由 `chain_initial` 把该极限下所有真实见证点归入同一条件，调用真实条件闭性；λ=δ 已插入；λ>δ，则实际封顶集中不存在δ之后的点，不能共尾于λ。真实闭性四项俱证。 `cap_stronger` 逐项证明真末端延长：δ不落在原真实成员以下，其他低点来自固定初段。无错误假设任意链并直接闭。
- `LocalCap` 单独明确原文由旧初等壳和旧驻性选出的局部实际条件数据：δ∈S下截止，β序列实际共尾且严格在δ下，小族是允许旧族 P 子集并包含起点 p，所有小族条件点严格低于δ，小族内任给条件可尾端加强到超过任意γ<δ、也可分别加强到每个D_n。小族中的尾与稠密步是分别的真实局部条件，不直接假设同时满足。 `step_exists` 顺序先尾后稠密，用真末端延长保留大点；Nat递归构造实际下降链，证明起点加强、逐项属P及正确D_n、实际点位低于δ、由β实际共尾得真链并共尾。chosenCap 直接以此前已经证明确切真实 cap 构造，真末端延长全链与起点。
- 若这一特定外部递归所得确切真实 cap 属于允许旧族 P，则各 D_n 在 P 上真开放推出真 cap 属于所有D_n；若每个起点 P 都有这种局部小族及其实际 cap 的旧可用证据，则逐起点得 `DenseOn P (⋂n,D_n)`，即真正相对允许族的稠密开交。没有假定交稠密或已存在同时命中点；实际旧 cap membership 保持显式，不能由外部可数并误作旧内部并。
- 边界：只证明27.3外部封顶构造，原文旧初等壳存在及驻集交δ、内部可数性、旧可定义单步以及旧模型形成整个封顶的公理推导尚未整体编码。此证明不要求θ在外部不可数、不声称任意外部下降链具有旧封顶、不假定原文完整内27.3、不添序数列/实数、ω₁ 保持、ZFC 扩展或相对一致性。固定来源 dea445f3a2bc0b0ee7af880891724509c0231dc1，章源SHA与独立严审冻结记录相同。仅一个明确外部证明子对象。
- 复现：formalization 目录 `lake build MathLibrary.Logic.ClubShootingCap` 和 `python3 verify_sources.py --index source-anchors/book-club-shooting-cap/club-shooting-cap.jsonl`。
