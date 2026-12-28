# 真实有限序、可构造层编号与定义树三个例题

- [同书域补充锚页（不是原教材新增章）](../../source-anchors/book-logic-and-set-theory/appendix-g-constructible-order-examples.md)、[独立来源索引](../../source-anchors/book-logic-and-set-theory/constructible-order-examples.jsonl)。真实第18章原题18.1–18.3，固定修订 dea445f3a2bc0b0ee7af880891724509c0231dc1。章源 SHA256 35481331808e4119d1668040aa7674f18c316224ab4648cce3f98e2fea867b3a，五题独审冻结答案聚合 SHA256 f398d6df9dedac73284a5c80fac8348da784d83bb4d49d0be0bd05d30a403c1d 精确一致。各题原行 45–49、51–55、57–61；固定答案990–994、996–1000、1002–1006。未读取实时共享答案。
- 直接复用已发布 ConstructibleExamples 真初始四层/Def_pair/无参数及单元素码，ConstructibleCodeWellorder 真实公式/参数长度单射编码及构造层真实递归（固定 HEAD bda8991d8c2259f6c57c27e07300d730ae1b01b6 依赖逐字节相符）。Mathlib 真实 Fin/WellFounded/Nat.find/Equiv.swap/SetTheory ZFSet 及 List.ofFn 直接复用；未发现这些具体教材源配对对象有直接 Mathlib 重复。第18章原定理已发布部分不重计。
- 18.1：真实 n 个位置反序及自然键良基/全比较，逐层旧比较一致却有新点排在旧前，实际关系并精确等于自然数反序，假设良基则最小元 m 的前项 m+1 矛盾；初段条件被明确用实际反例区分。
- 18.2：实际 Def 层分类得恰两个新成员 c,d，真实非空公式与恒真公式各以零参数定义其一。全语法编号单射与交换到0，最小号来自实际非空定义纤维 Nat.find，并逐码证最小性。在最低编号对应无参数公式时，任何相同编号的定义码必相同；故另一新成员最小号正。实际新成员的最小号严格不同，比较由编号决定，不受参数字典序影响。旧层键0/1，新层2+最小编号，两实际拉回严格良序均保持旧层比较和旧先于新，两个新成员的相对位置确实交换。
- 18.3：真实 FormulaTree 以层号、语法、有序子树为节点；TreeEvaluates 强制实际层参数来自相应子树读值，且实际定义值不在解释层；逐证明归纳、真实语法和有序子树相等导致实际所有参数一致，证明一般读值唯一。叶(1,z=z) 读 b={∅}，根(2,z=y) 用该叶读 c={b}，另无参根(2,z=z) 读 d=L2；三个评价当且仅当对应真实集合值，且 c,d 在L3不在L2。
- 3 个完整配对习题/3 个锚主声明；不计辅助声明或18.4/18.5。外部 Lean 真实集合/序数/公式/有限树，标准公理含 Classical.choice，不声称内置 ZF 无选择或 L 内部选择结论。新工件不改先前任何锚页、共有聚合或受限章节。
- 复现：formalization 内 `lake build MathLibrary.Logic.ConstructibleOrderExamples`、`python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/constructible-order-examples.jsonl`。
