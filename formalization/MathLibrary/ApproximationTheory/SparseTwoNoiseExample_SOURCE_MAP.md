# Approximation theory — Ch.72 actual two-dimensional eight-node noise gain and complete exercise 3

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent complete source object lines81–88, exercise3 lines131–135 and full answer3975–3990.

- 81–88 example h-e8a7ff5e29770605: 实际二维L=2稀疏网格恰八点：原点−1/4、两半圈点零、四轴四分之一/四分之三圈点和(π,π)各1/4；真实组合五个张量项，总权重1、绝对权重和3/2，准确可达噪声3δ/2，小于组合系数和5。 显式有理四分格编码嵌回真实 xGrid，精确证明嵌入、成员、基数、同一真实 sWeight 的有限六项和、三类全点权重。证明真实组合 shell 五项和及绝对权重，复用已严格验的锐噪声结论。
- 131–135 exercise h-b75dea6947172c5d: 完整配答：实际同一公共网格有界误差，两级组合数噪声界，实际合并权重加权和及绝对和精确最大误差、实符号达到；实际二维L=2五项组合、八节点全体真实权重、归一总和与3/2、精确3δ/2。 完整复用已验70–77与79行的真实数学结论，独立证明二维具体例；配答包含两个粗界、实际加权差和、达到的上界、全八点及真实精确增益，不把抽象式混作数值例。
