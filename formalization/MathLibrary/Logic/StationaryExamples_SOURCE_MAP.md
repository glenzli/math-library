# 驻集、压低函数、对角并及完全分拆的配对练习：形式化来源

- [稳定锚文稿](../../source-anchors/book-logic-and-set-theory/20-stationary-examples.md) 与 [独立来源索引](../../source-anchors/book-logic-and-set-theory/stationary-examples.jsonl)。
- 固定教材源修订 dea445f3a2bc0b0ee7af880891724509c0231dc1。第20章 SHA256 8b49b391fc1dad03dafa117c91774e6d0d9441c460d228c96824bc09003d9166；五题答案聚合 SHA256 b6d2aec8166d52fc2bd4402ad57b97f5f2be1b9e0e43912b27517a5e35db583f，和独立严格审核冻结记录逐字节一致。只读取固定旧 Git 快照的解答，不访问或修改共享活动 SOLUTIONS。
- 直接复用冻结的真实 ClubStationary (tree 1485bb96f1e9512171424edef1941b5f709736d2)、StationaryCofinality (tree f363ac6d25114d48fd729d68201005753efcd9cb)、StationarySplitting (tree 3c490330ac37364f584415e941d6fc60acb0aa87) 的实际 Club/Stationary/diagonal、小族交、对角交、Fodor、实际共尾性类、后继分拆。Mathlib 现有基数正则性、初始序数、ordinal 后继和右加法极限、实际基数加法、真实集合并与子类型等直接复用。未查到此五个指定实例直接已有完整数学对象；不重做/重计一般定理，部分局部尾部论证与 StationarySplitting 私有辅助有关，但只计已核验原练习结论。
- `stationary_inter_and_tails`：练习20.1，固定题解1056–1060。直接用已有任意小族club交，Bool的提升类型为两元素，实际二元交属于club，然后驻集与之相交。域内严格尾段的真实闭性/无界性证明，因而任一严格尾部驻，并证更大的非严格尾部亦驻。
- `distinct_cofinality_classes`：练习20.2，题解1062–1066。对实际 ℵ₂，证明正则不等式和 ℵ₀、ℵ₁ 两 cofinalityClass 的参数条件，直接调用已证真实驻性，实际序数cof为一个基数，借 ℵ₀<ℵ₁ 证无交，不重复计入命题20.1。
- `regressive_stationary_boundary`：练习20.3，题解1068–1072。任何实际压低函数排除0，Fodor得到实际驻纤维；它与真正非零极限club及其中一成员上方尾段先后相交给两个不同点同值，排除单射。真正的后继序数域在无限初始序数无界；用 β+ω 构造非零limit club的无界性，真实 ordinal card_add 和 ℵ₀<κ 得域内界，然后该club排除后继域。实际前驱选择的等式和子类型注入证明压低且单射（不是假定映射存在）。
- `diagonal_nonstationary_boundary`：练习20.4，题解1074–1078。明确所有族成员为域内子集，非驻等价地存在实际回避club；对角club与对角并实际无交，故不驻。真实单点族 {succ i} 每一点内在域中且被尾段club避开，真实对角并等于后继域（双方向），无界并非驻。体现正常理想的对角并闭性而非任意并。
- `coarsen_stationary_partition`、`limit_omega_one_partitions`：练习20.5，题解1080–1084。非零极限集club且驻，通过真实后继基数分拆定理取得完全驻分拆。对任何正基数ν≤κ，明确构造从κ初始序数到ν初始序数的实际满射：域内恒等、其余0。实际 Q_j 恰是所有映到 j 的旧组的并，定理签名明确给出此等式、满射、逐组驻性、两两不交和全部新组并等于原集；综合定理特化到真实ω₁的非零极限序数集并给出所有指定非零基数。不是只挑部分旧组或假设新分拆。
- 计本章五个独立完整配对练习、六个锚定声明；不声称内部ZF/choice，不计旧一般定理。实际书域 book-logic-and-set-theory 的唯一编号20页；不动旧锚、模块及共享聚合。
- 复现：formalization 中 `lake build MathLibrary.Logic.StationaryExamples`、`python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/stationary-examples.jsonl`。
