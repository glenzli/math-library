# 原子迫使与实际集合真值引理：形式化来源

- [稳定锚文稿](../../source-anchors/book-atomic-forcing-truth/01-atomic-forcing-truth.md) 与 [独立来源索引](../../source-anchors/book-atomic-forcing-truth/atomic-forcing-truth.jsonl)。
- `MathLibrary.Logic.AtomicForcingTruth.atomic_truth` 对应《逻辑与集合论》22.1原子真值引理 (22.4) 的全部三项外部实际语义：成员、包含、等号，与存在一个泛型滤子条件按 (22.2)–(22.3) 迫使该原子关系完全等价。未找到 Mathlib/项目现成原子迫使或该真值引理；本批不重复已完成的 Cohen 序列、club shooting 等具体偏序结果。
- `Names` 是一个实际良基名称集合的外部呈现：N 为名称类型，P 为偏序条件，children 给出真实的子名称与条件对，rank 给出真实序数，直接子名称严格较低。对每个给定 G，`value` 使用真实良基递归与 `ZFSet.range` 将恰好条件属于 G 的子名称值构成一个真实 ZFSet；成员等价 `mem_value` 逐项证明。没有抽象输入集合值、成员关系、等价或满足谓词。该表示允许任意有良基秩的名称集合，不要求编码旧模型的整个集合论公理系统。
- 定义排序的秩对 (max rank, min rank)，证明更换任一个名称为真实直接子名称后，排序秩对严格字典序下降，包含交换后的调用。以实际 `WellFounded.fix` 一次构造 (22.2) 的成员关系和 (22.3) 的两个方向包含，等号读取两个已构造包含；没有假定任何递归迫使关系或真值公理。`forcesMem_iff`、`forcesSub_iff`、`forcesEq_iff` 精确给出原文递归公式（全下锥稠密，不是仅存在一个延长；包含量化真实直接子名称及共同加强）。逐个证明随条件加强而保持。
- 外部滤子是真实非空、向弱闭、向强有向，并遇到指定旧集合族所有实际全局稠密成员。旧族必须包含原文中使用的成员见证集 MemWitness、下锥成员集 BelowMember、包含/反例二分集 SubDecision，以及对加入不相容条件的操作封闭。实际证明局部稠密加不相容条件成为全局稠密；含锥顶的滤子不可能遇到不相容支，因此确实遇到局部要求。独立证明成员见证集和下锥成员集在相应假设下稠密，SubDecision 总是全局稠密（否定包含递归条件给真正的加强反例）。
- 在同一真实良基排序秩对上同时归纳：成员的语义⇒迫使用实际成员值见证、低阶等号真值及共同加强，逆向用实际稠密见证与低阶等号真值；包含的迫使⇒语义用局部密度与低阶成员真值，逆向因真实包含及低阶成员真值排除二分中的反例支；等号由两向实际包含、共同加强、迫使单调性及真实 ZFSet 外延性。所有方向成立，主定理不是仅形式化一个方向或借已知真值公理。
- 语义边界：原文旧模型 M 提供根据条件、名称的内部集合可定义性及稠密旧集合 membership；本批将这些准确局部旧族包含与闭包作为显式外部假设，并实际证明所有稠密性和原子语义等价。未机械构建 M⊨ZFC、从 M 的内部公理推导这些旧族封闭、泛型存在、量词 forcing、ZFC 保持、扩张存在或相对一致性；也不声称已验证旧模型中名称秩与外部秩的内在绝对性，仅使用给定实际良基呈现。固定源修订 ccd38b8426064209aac02edef33fffa2c37bad7a，源章 SHA 与独立审核冻结记录精确匹配。
- 复现：`lake build MathLibrary.Logic.AtomicForcingTruth` 和 `python3 verify_sources.py --index source-anchors/book-atomic-forcing-truth/atomic-forcing-truth.jsonl`（formalization 目录）。本批不编辑共享入口、旧文件或其他模型论范围。
