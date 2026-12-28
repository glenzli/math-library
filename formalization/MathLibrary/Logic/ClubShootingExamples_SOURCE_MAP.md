# 真实末端延长的有限比较、可数闭性外部边界与不交稠密要求

- [同书实际补充锚（非原教材新增章）](../../source-anchors/book-logic-and-set-theory/appendix-i-club-shooting-examples.md)、[独立原题配对索引](../../source-anchors/book-logic-and-set-theory/club-shooting-examples.jsonl)。固定源 dea445f3a2bc0b0ee7af880891724509c0231dc1，真实 ch27-ex01、03、04。章 SHA256 717a44ccc5e44b626162d2dcea155182ff266af849b354f46397049c086c72d8 与五答案独审冻结聚合 SHA256 b899119f591d2d798569256aff83753046ef5a4769780af57a87f8e0e40f9d1d 精确匹配；题面43–47、55–59、61–65，固定对应答案1295–1299、1307–1311、1313–1317，未读取活动共享 SOL。
- 复用已发布 ClubShootingUnion 的真实 Condition/EndExt/append/DenseOn 与 ClubShootingCap 的真链初段、真封顶及 OpenOn（固定 HEAD bda8991d8c2259f6c57c27e07300d730ae1b01b6 依赖逐字节匹配）。Mathlib 的实际有限集/可数集、Ord/cardinal/正则性、真实有限初段、选择与自然数递归直接复用；未发现本教材三个具体对象被直接形式化。未重复一般主条件或旧泛型并结论。
- 27.1：任意实际 θ>7 的真有限闭有界条件由实际有限、截集极限点有限不共尾及真实最大元构建。S=Iio θ，实际四指定集合全部合法；p⊆q 然而 2∈q、3∈p、2∉p，任何共同加强都违反真正固定初段。直接双向不加强；指定 {1,3,5,7} 真加强两个指定集合，逐成员检查。精确外部有限数学，不要求 θ 外部不可数；不构建老模型内有限集合形成。
- 27.3：**原内部范围 partial**；完整实际外部 ω1 条件类型严格证明 CountablyClosedActual 当且仅当 ClosedBelow。正向对真下降链并 U 空/有最大/无最大分情形：真可数并和可数满枚举、外部 ℵ1 正则性得 U 的上确界严格低于 ω1；有最大元时真实链恒等初段给直接条件下界，无最大元时真上确界非零极限且 S 闭得属于 S，复用已证明的真封顶构造。反向真实 δ<ω1 遗漏极限，以真实 Iio δ 满枚举及逐步超过前值/枚举项的递归造 S∩δ 真严格共尾列，实际有限初始段成真条件下降链；假共同加强含全部点且闭性含 δ∉S，矛盾。原章旧模型 κ=ω1^M 未必是外部ω1，旧模型的内部可数性、递归和封顶形成未整体编码，明确保留 partial，不以外部证明冒充完整旧内部 theorem。
- 27.4：任 θ>0、b+ω及succ b 仍小于θ、允许旧族 P 非空且真单点 append 闭包，S=Iio θ；从每条件取空/最大界并实际追加对应极限/后继，真新最大元和真 EndExt，分别稠密。唯一最大元不能兼为极限后继，故不交；分别命中后追加另一类，确证掉出非开。实际外部ω1全族满足所有条件，亦提供一般 θ 的精确条件结论，不要求 θ 外部不可数，也不推断任意旧内部集合形成。
- 2 个明确完成的配对范围、1 个原内部 partial 但外部真数学整体完成的对象、3 个真实锚主声明，不额外计辅助声明；无旧共享路径/聚合改动。27.2、27.5 不计本批。
- 复现：formalization 内 `lake build MathLibrary.Logic.ClubShootingExamples`、`python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/club-shooting-examples.jsonl`。
