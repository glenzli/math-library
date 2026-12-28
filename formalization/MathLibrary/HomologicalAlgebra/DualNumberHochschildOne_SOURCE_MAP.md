# 双数代数的零、一次 Hochschild 上同调（练习22.2）

来源：《同调代数》第22章 [练习22.2](../../../books/homological-algebra/22_hochschild_bar_resolution_and_yoneda_cup.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，85–89行，`ch22-ex02`，区间 SHA256 `346b59fd3d5748fb6b74d5a3b9265d78e1c528cbc38ae3c6edb900c92d35b283`，固定修订整章 SHA256 `060fb2cd7a833f4be30ee43056f0001edf85f6f90513bba8f8e3bd2365eacde4`。

配对 [练习22.2 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十二章)，731–735行，`ch22-ex02-answer`，区间 SHA256 `82e4f9b48b0c02ece909ddaaea7a2158dfb8664e6a949d1cf6f471b5ea97d7a3`，固定修订整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。普通上链和微分公式35–49行 SHA256 `231e32ec1cade76181af77c43c41d3071513aff738e3ad76f0f162f3f61b3dbe`。上述精确区间在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前均逐字一致；其他章内变化仅引文，不涉及本题。

[Lean 源码](DualNumberHochschildOne.lean) · [局部来源索引](DualNumberHochschildOne_SOURCE_INDEX.jsonl)

- 复用 [HochschildBinaryInsertion](HochschildBinaryInsertion.lean) 的真实一次普通微分，WorkResult tree `c20fcd47583623d1b366af8b2f1d057ccb5cacc4`、Lean SHA256 `7f3e02a02bb581a391c9cc4717321553f982ce12d7764ac8792a98ab3cfe4ab1`，冻结及当前完全一致。
- `A/x` 为实际 AdjoinRoot (X²) 即 k[X]/(X²) 及根 x，`powerBasis` 复用标准首一多项式幂基，真实基为1,x，`c0/c1` 是真实线性坐标，x²=0。
- `deltaZero/deltaOne` 是实际普通零至一次、一次至二次微分。`deltaZero_eq_zero` 与真实零次核 `HH0` 的实际基 `HH0Basis` 证 HH⁰=A。
- `Dval w=c1(-)•w` 是直接在真实商上构造的线性上链；`derivation_leibniz/Dval_closed_iff/allowed_iff` 对全部元素证明实际 Leibniz 条件等价于 2c0(w)=0；`derivation_determined` 证任意导子由 x 处值唯一决定。
- `charTwoEquiv/nonTwoEquiv` 给两种真正线性同构。 `boundaries` 是实际交换子像在 cocycle 中的逆像，证明为零；`HH1` 是真实商，`cocycleToHH1` 是实际零边界商同构。`HH1BasisCharTwo/NonTwo` 及代表计算给特征2的两个导子 x↦1,x，非2特征的一个 x↦x，且均送1到0。
- 完整配对；只证明真正普通 Hochschild 零/一次上链同调，不冒认一般 bar/Ext 比较。59 个声明实际 Lean 内核及标准公理核验，仅本地冻结，无提交推送。
