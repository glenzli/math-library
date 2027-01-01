# 第42章练习42.2：模七三次 Fermat 曲线的真实扩域点数及 ζ 分子

[题面](../../../books/classical-number-theory/42_fermat_curve_zeta_numerators_from_jacobi_eigenvalues.md) 73–77 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2179–2186 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题及配答完整对应：实际底域三次 Fermat 曲线齐次非零标量商的点数 N₁=9；原生扩域 GaloisField(7,2)、GaloisField(7,3) 的真实齐次商空间经归一化图与仿射/无穷远根纤维、真实域范数平方判别和原生最小多项式纤维精确等价。二次及三次不可约单首多项式系数图与真实无根条件逐项核验，分别得到共同非零立方值 6、35，仿射点60、321及无穷远3，故独立实际 N₂=63、N₃=324。原生复值乘法特征标中三次单位根特征标由真实生成元确定，非平凡且积非平凡的全部指标恰为两同特征标对；真实 Jacobi 和定义的 α、β 之和 −1、积7，故实际乘积分子 P(T)=1+T+7T²。所有 n 的倒根幂和递推成立，S₀=2,S₁=−1,S₂=−13,S₃=20，并与独立实际 N₂、N₃ 的 7ⁿ+1−Sₙ 逐项吻合。此题不声称一般 Jacobi 提升、一般任意阶或所有扩域点数公式。三模块共79个具名声明经独立导入复核一致；原题只计一项。

三个依赖闭合模块：[计数核心](CubicExtensionCountingCore.lean)、[真实扩域计数](CubicExtensionProjectiveCounts.lean)、[分子及完整习题](CubicExtensionZetaSeven.lean)。

[来源索引](../../source-anchors/book-classical-number-theory/cubic-extension-zeta-seven.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-cubic-extension-zeta-seven.md)。
