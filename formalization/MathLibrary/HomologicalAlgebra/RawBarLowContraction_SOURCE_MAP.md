# 未正规化 bar 低次微分与收缩（练习22.1）

来源：《同调代数》第22章 [练习22.1](../../../books/homological-algebra/22_hochschild_bar_resolution_and_yoneda_cup.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，79–83行，`ch22-ex01`，区间 SHA256 `68c4cb60ab46bddcc7e60077189adf579dc2fc30f0fe4194f8c687fd4e60ea19`，固定修订整章 SHA256 `060fb2cd7a833f4be30ee43056f0001edf85f6f90513bba8f8e3bd2365eacde4`。

配对 [练习22.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十二章)，718–729行，`ch22-ex01-answer`，区间 SHA256 `1953f03a59e7ce98d8dec80e807e923a30f697d6b5b20cda0c4f4a87fac68ca6`，固定修订整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。bar微分及收缩定义19–31行 SHA256 `174a8956818da661c3675d74a38ba13b5e8136b0548aa5ac59977ec4e1346014`，这些精确区间在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前完全一致。其他章内变化仅引文。

[Lean 源码](RawBarLowContraction.lean) · [局部来源索引](RawBarLowContraction_SOURCE_INDEX.jsonl)

- 复用 [CyclicNormDegreeTwo](CyclicNormDegreeTwo.lean) 的真实相邻合并线性映射作为非循环 d1，冻结 tree `45a4bfe79c022ec2f661507bcd994acc935490da`、Lean SHA256 `4450adea7b74951d0ab0c26f2a37dbd92ebf6188280d9864d31fe41ba6cb388c`，与当前逐字一致。
- `B0/B1/B2,d1/d2` 是真实二、三、四张量空间及相邻合并微分，`d1_tmul/d2_tmul` 核证题解全部公式。 `s0/s1` 是前插真实单位的 k-线性映射，`contraction_tmul/contraction` 验证纯张量及全体 B1 的实际线性映射收缩恒等。 `square/exact_mid` 给真实低次平方零和像核相等。
- `left0/left1` 是真实左端乘法作用；`s0_left_first/s0_left_second` 给多项式环中的两个纯张量(1,X,1)与(X,1,1)。`probe` 为真实三系数(0,1,0)抽取并相乘的线性映射，得前者1、后者0，`nonleft_linear_maps` 证明两个实际线性映射不同。
- 完整配对，限低次未正规化 bar 计算；不冒认一般 bar 自由分解或比较。32 个声明实际内核与标准公理核验，仅本地冻结，无提交推送。
