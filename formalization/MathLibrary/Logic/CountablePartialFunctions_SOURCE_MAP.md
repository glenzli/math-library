# 可数定义域部分函数的组合构造：形式化来源

- [稳定锚文稿](../../source-anchors/book-countable-partial-functions/01-countable-partial-functions.md) 与 [独立来源索引](../../source-anchors/book-countable-partial-functions/countable-partial-functions.jsonl)。
- `MathLibrary.Logic.CountablePartialFunctions.countable_partial_function_construction` 对应《逻辑与集合论》第26章26.2证明第34–38行的独立组合子结果。证明实际可数定义域部分函数条件的外部可数闭性、未使用坐标、两个实际稠密要求及泛型并的唯一总满射。不是整项定理26.2的 CH 结论，也不是定理26.1的不添序列/保持。未找到 Mathlib 或项目内此综合构造的现成定理；不同于已形式化的有限域 Cohen 条件。
- `Condition I X` 直接以真实单值函数图集合和图的第一投影可数性定义；不要求值互异。加强为图反向包含。由下降列图包含递增，任两个成员来自有限指标中的较大者，证明实际图并仍单值；第一投影和可数并交换，由可数并可数证明并的定义域可数，于是并为实际共同加强。这里是 ambient 条件空间的真正可数闭性，不断言任意外部下降列的并仍在旧模型的允许族内。对实际不可数 I，利用每个条件可数定义域证明总有未用位置。
- 为兼容原文旧模型的 δ=ω₁^M 在外部未必不可数，旧允许条件族 P 另只假定每个条件有未用位置 Fresh、对使用未占坐标的单点插入封闭 InsertClosed。这恰是两稠密性证明使用的局部事实；没有把旧 δ 的内部不可数性冒充外部不可数。实际 insertAt 保持单值及可数定义域、确实是加强；若指定坐标已出现则用原条件，否则写任一 X 值；指定值要求在未使用位置写该值，两种要求均证明真实稠密。旧要求族包含这些实际稠密集、给定实际非空/允许族内/向弱闭/有向的泛型滤子，逐坐标获得图成员并以共同加强证明唯一，得到 IsUnion 的双向图等式，并用所有值要求推出 Surjective；图等式证明整个函数唯一。
- 固定修订 a5100d5f45bcba3bda315999df2313a17dbf04b6，源章 SHA 与独立审核冻结记录精确相符。只计上述一个外部组合证明子对象，不据此机械证明旧 M⊨ZFC 的内部可数闭性、可数序列保持、CH、基数压缩或 forcing 扩张/相对一致性。未修改共享聚合和旧模块。复现：`lake build MathLibrary.Logic.CountablePartialFunctions` 及 `python3 verify_sources.py --index source-anchors/book-countable-partial-functions/countable-partial-functions.jsonl`（formalization 目录）。
