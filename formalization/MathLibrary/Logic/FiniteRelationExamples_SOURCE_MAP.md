# 有限关系修补与全部等价划分：精确来源

- [实际书域01锚](../../source-anchors/book-logic-and-set-theory/01-finite-relation-examples.md) 与 [固定独立索引](../../source-anchors/book-logic-and-set-theory/finite-relation-examples.jsonl)。
- 固定 dea445f3a2bc0b0ee7af880891724509c0231dc1；第01章 SHA256 01637a10496409323b6de1edb679a9de91db2a814ca52ba4efe7db6dfaeacc09，五配对解答聚合 SHA256 1cd3938a0531cf50f342abc49266c3e29c4ae2156240de81fb71ed3bf5da51d7，均精确匹配独立严格审核冻结记录。只读取固定 Git，不改或读活动共享答案。
- 直接复用 Mathlib 真实 Fin3/Fin5/Bool、Finset 关系的 erase/insert、实际图像、全定义与单值的有限可判定条件、函数单/满射、等价关系及代表函数同值。真实有限实例用内核核验的 decide（不使用 native_decide），源中具体修补和三划分未发现 Mathlib 已有，通用组合/逆像/同值性质不重复计数。无自定义仓库依赖。
- 01.1：实际 Fin3 的0/1/2 对应1/2/3，Bool 的 false/true 对应 p/q。真实 R 三有序对，实际输入3缺值且输入1双值，故全定义/单值失败。定义实际擦除并插入，已存在 old 与原无 new条件下，对真实有限域和布尔值逐有限情形证明修补真函数图 iff old的第一坐标1、新对第一坐标3。实际四图为(a,q,b)，对应唯一删除(1,非a)加(3,b)，每个允许修补属于该族、每族成员实际可达且两两不同；函数实际取值、非单射、满射 iff a或b=p，严格分类。所有声明由真实内核经有限枚举证明，不是输出代码模拟。
- 01.4：实际 Fin5 0..4 对应1..5。对任意 Prop 值关系 r，等价性及1R2、2R3给1/2/3相关，1非4。分情况1R5、否则4R5、否则均非。三个实际代表函数，逐有限元素原关系相关其代表；逐代表可能值，相异由假设和对称性排除，相同由自反，于是原关系外延恰为对应同值关系。反向三个同值关系是真等价并满足条件；实际全部块为所有真纤维的 Finset 像，内核精确核验原答案三块列表。以1/5或4/5真实关系区分三关系，穷尽且无重复。
- 两个完整实际配对 / 两独立内核锚；01.2/3/5未计。实际书域01唯一页；未改旧批、共享聚合。复现 formalization 下 lake build MathLibrary.Logic.FiniteRelationExamples 和 python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/finite-relation-examples.jsonl。
