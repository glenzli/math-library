# 外部枚举的实际下降链：原题26.3的条件化外部部分

- 固定独立严格审核源 rev `dea445f3a2bc0b0ee7af880891724509c0231dc1`，
  `books/logic-and-set-theory/26_countably_closed_forcing_and_ch.md`
  67–71；实际原配对答案 SOLUTIONS.md 1273–1277。
  章节 SHA256 `f425eb33b527d98cd708a6c525146d8eb0f55a1d641d075cf4c2b454f8d7698a`，
  全5冻结配对答块聚合 SHA256
  `c7fd622fddff12af28ddeda8730820b3b1f0465880249d53ba4a116b33aebf8f`，
  与独立严格审核冻结字节完全匹配。只读固定 Git 原文。
- 复用实际 CountablePartialFunctions.Condition、Stronger、insertAt、
  Domain、Fresh、InsertClosed、chainUnion，冻结版本
  bda8991d8c2259f6c57c27e07300d730ae1b01b6；直接使用 Mathlib 实际
  ZFSet.pair/pair_inj/range/insert、传递性、序数成员、Fin 有限域、
  自然数与序数真注入。旧模型允许族和外部全条件空间保持区分。
- e:ℕ≃δ 与固定 x₀∈X 作为外部给定的明确旧序数成员枚举、旧值。构造实际
  finitePrefix 图，恰为所有 (e k,x₀), k<n。真实 Fin n 范围给有限图，
  实际单值、可数域；e 的实际单射使 e n 未用，后继图是已证实际 insertAt；
  空条件及旧插入封闭给每项属于旧允许族。真旧条件族 Fresh 意为至少一个
  未用坐标；旧共同下界会覆盖整个外部 δ，矛盾。ambient 真 chainUnion 恰
  常值总图并确不在旧族，区分外部可数闭性和旧模型闭性。
- 真实 ZFSet prefixCode 直接由实际空集、Kuratowski 对插入递归构成，
  逐成员证明其真实 Encodes 图等价。M 传递、δ/X∈M、OldFiniteClosure 的
  精确有限操作闭包给逐项真旧成员资格；每 e n 是真序数。真实 sequenceCode
  为所有实际自然数序数-index/前缀码集合对的 ZFSet.range，证明每个真 n
  的准确唯一值。显式 OldChainLower 仅针对真实编码、整图属于旧 M、
  全项旧允许且下降的序列，假定有允许族内共同加强。若此实际整图属于旧 M，
  则有旧共同下界，与前证矛盾，故真实 sequenceCode ∉M。此明确区分每项
  旧与整列不旧。
- 原题仍标记 partial，完整证明的是局部闭包下真实的外部组合和旧集合编码，
  不声称已构造整个旧传递模型的 ZFC 满足关系或从旧 δ=ω₁ 的内部不可数性
  形式推出 Fresh、旧 ZFC 的有限配对插入闭包与整个旧可数闭⇒OldChainLower。
  外部双射不能当作旧集合。一个原题 partial、一个实际书域新锚 Q.1；
  不改旧章锚/共享入口/原教材章。
- [源索引](../../source-anchors/book-logic-and-set-theory/external-omega-chain.jsonl)。
  复验 `lake build MathLibrary.Logic.ExternalOmegaChain` 与
  `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/external-omega-chain.jsonl`。
