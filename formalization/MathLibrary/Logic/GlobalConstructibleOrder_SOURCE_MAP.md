# 实际构造层全递归相容良序与最初极限、后继层的序型

- 原教材固定 rev `dea445f3a2bc0b0ee7af880891724509c0231dc1`，
  `books/logic-and-set-theory/18_coherent_well_orders_and_finite_definition_trees.md`
  69–73；实际原题解 SOLUTIONS.md 1014–1020。章节 SHA256
  `35481331808e4119d1668040aa7674f18c316224ab4648cce3f98e2fea867b3a`，
  全5对冻结答案聚合 SHA256
  `f398d6df9dedac73284a5c80fac8348da784d83bb4d49d0be0bd05d30a403c1d`，
  匹配独立严格审核实际冻结字节。只读固定 Git 原文，未读取活动共享答案。
- 复用冻结真实 `ConstructibleHierarchy`、`ConstructibleCodeWellorder`、
  `ConstructibleCardinality`、`ConstructibleExamples`、`ReflectionExamples`
  及其真实依赖，固定依赖版本 bda8991d8c2259f6c57c27e07300d730ae1b01b6；
  不重做此前局部后继/极限构造，不将旧支撑事实视为新增原题。直接使用 Mathlib
  Ordinal.limitRecOn、wellorders、InvImage、typein_surj、card_typein、
  Sum.Lex 关系同构和 type_sum_lex、有限与无限实际类型基数等基础事实。
- 真正全序数递归：stageRel 以 Ordinal.limitRecOn 定义；零层为空，后继使用
  已证实际 least-code successorRel，以证据测试 IsWellOrder 实现 well-founded
  recursion，技术备用假关系分支由实际同步超限归纳的第一分项证明始终不触发。
  极限由真实 earlier-layer union 构造。stage_properties 同时证明每层真良序、
  每先前层的真实关系限制一致、旧成员严格排在新成员之前；极限的配套条件由
  各先前阶段真实归纳结论提供，非假设结果。真正序数在 Lγ 的成员判定加上
  该相容性质、良基不对称及无自环证明序数次序严格 iff 原序数 <。
- Lω 的成员都在某实际有限层，任一点的全部真实前驱都被限制于该有限层，
  构造实际注入及 Finite 证明。实际 Lω 外部 card=ℵ₀，故序型至少 ω；
  若大于 ω，由真正 Ordinal.typein_surj 得实际编号 ω 的点，真实前驱类型
  card=ℵ₀（card_typein），与 Finite 矛盾。故实际 stageType ω=ω。
  此处实际 ZFSet member 类型处于上一 universe，因此 stageType 的序数使用
  精确的 u+1 universe，外部基数用 canonical lift 比较。
- 真实一阶 tailFormula 恰“z 是序数且 z=n 或 n∈z”，复用真实 ordinalAt 语法，
  逐项证明 Relative 语义在实际传递 Lω 中与真语义一致。tailCode 使用实际 n
  参数，definedSubset 的真实数据恰所有 j≥n 的有限序数。每真实尾集无限
  （k↦n+k），各尾集实际单射（较小 n 作区分点），code_mem_Def 给实际后继
  层成员，而若在 Lω 某有限 L_k 中，j≥n,k 的真实成员经实际传递性将属于
  L_k，与其真实序数部是 <k 矛盾。新段是实际 Lω+1 成员中不属 Lω 的子类型，
  由实际尾集单射得到真实 Infinite，继承真实后继层良序。
  layerSumIso 构造双向实际关系同构：Lω + 实际新成员的 Sum.Lex 至真实
  Lω+1。逐两段反解和关系四种真实组合验证（不是只假定尾段存在）。
  真后继序型=旧序型+新序型，新段无限故至少 ω，给总序型≥ω+ω。
  直接用实际构造层基数定理给两个实际 ZFSet 层均 card=ℵ₀。
- 完整原练习18.5，真实主定理覆盖全部分项；一原题、一实际书域新锚 P.1，
  不新增原教材章、不改过去锚或共享入口。外部 Lean 真集合论的标准公理
  检验，该相容族并不被误称为 L 内的单一集合或无选择 ZF 内部元理论证明。
- [源索引](../../source-anchors/book-logic-and-set-theory/global-constructible-order.jsonl)；
  复验 `lake build MathLibrary.Logic.GlobalConstructibleOrder` 与
  `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/global-constructible-order.jsonl`。
