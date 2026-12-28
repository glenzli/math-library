# 不添 ω 长序数列时实际模型相对 ω₁ 保持

- 固定独立严格审核 rev `dea445f3a2bc0b0ee7af880891724509c0231dc1`，
  `books/logic-and-set-theory/26_countably_closed_forcing_and_ch.md`
  61–65；实际原配对答 SOLUTIONS.md 1267–1271。
  章 SHA256 `f425eb33b527d98cd708a6c525146d8eb0f55a1d641d075cf4c2b454f8d7698a`，
  全5配对答块聚合 SHA256
  `c7fd622fddff12af28ddeda8730820b3b1f0465880249d53ba4a116b33aebf8f`，
  与独立严格审核冻结字节匹配。仅固定 Git 原文。
- 复用被冻结的 CountableSequenceFusion.OrdinalSequenceGraph、
  FiniteFunctionCollapse.NatSet/mem_omega_iff 及真实依赖，冻结版本
  bda8991d8c2259f6c57c27e07300d730ae1b01b6；复用 Mathlib 实际
  ZFSet.IsFunc、真实成员/乘积/有序对、传递性以及真序数的三歧性。
  不重复前面的序数列融合或不添序数证明，也不是简单替换外部 ℵ₁ 的库定理。
- 真 ActualOnto 是真实 ZFSet 函数图及满射性质。RelOnto 为相同数学性质但
  逐项显式限定图成员、域和值域成员、图唯一值于某个真实传递模型。若三个
  相关集合均在 M，传递性使每个实际成员也在 M，逐项证明 RelOnto iff
  ActualOnto。故任何真正旧图在 M⊆W 两模型的该真实有界图性质绝对。
- 模型相对 CountableIn 采用非空集合存在 ω 满枚举的标准可数性刻画，
  空集单独；图必须真实属该模型，不是外部 Cardinal.Countable。
  FirstUncountable 是该模型给出的真正序数，真实自身无此可数见证、其每
  真序数前驱都具有该见证。原题已假定两个模型各有首不可数序数，故不额外
  证明模型存在或内部 ZFC 的首不可数存在定理。
- 对任意实际旧序数 a：旧真实满枚举图仍在新模型，由实际图绝对性给向上；
  若新模型有真实满枚举图，空集直接处理，否则真实 IsFunc ω a 的每项值
  是真正序数（实际 a 的成员），真实自然数序数的成员刻度使每个自然数恰
  一实际值，所以满足已发布真实 OrdinalSequenceGraph。原题明确前提
  NoNewOrdinalSequences 得图属于旧 M，由实际 RelOnto 等价在旧 M 中也为
  满枚举，给向下。没有用更强的“不添任意集合/不改变基数”前提。
- 实际 δ、ε 必非空，各自设为模型相对首不可数；若 ε∈δ，则 ε 在旧可数，
  向上得到新可数矛盾。若 δ∈ε，δ 在新可数，向下得到旧可数矛盾。
  真实序数三歧性给 ε=δ。完整原题给定“无新ω序数列”后的外部模型相对
  图语义结论；不声称已证明某迫使不添序数列的前提本身、内部 ZFC 满足
  关系的整套语法或内部证明系统。一个完整配对原题，一个实际书域 R.1
  新锚，不改原书、之前锚或共享聚合。
- [源索引](../../source-anchors/book-logic-and-set-theory/model-omega-one-preservation.jsonl)。
  复验 `lake build MathLibrary.Logic.ModelOmegaOnePreservation` 与
  `python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/model-omega-one-preservation.jsonl`。
