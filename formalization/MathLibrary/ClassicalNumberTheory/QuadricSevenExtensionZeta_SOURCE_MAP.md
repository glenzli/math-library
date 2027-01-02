# 第44章练习44.1：模七分裂及非分裂二次曲面的全扩域点数与形式 zeta

[题面](../../../books/classical-number-theory/44_diagonal_hypersurface_extension_zeta_and_parity_factors.md) 61–65 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 2262–2274 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原题与配答完整验证：在真实有限奇特征域内，以二次根纤维与本征二次特征标卷积得到 x²+d y²=t 的点数。四坐标齐次解的两对坐标纤维给出 A=q³+q(q−1)χ(d)，非零向量上的自由单位标量作用给出 A−1=N(q−1)，故真实射影点数 N=1+q+q²+qχ(d)。对底域 F₇ 的非平方 d，实际扩域平方性由 7ⁿ mod4 的奇偶性决定，故真实全一系数 Nₙ=1+7ⁿ+49ⁿ+7ⁿ，非平方末系数 Nₙ=1+7ⁿ+49ⁿ+(−7)ⁿ；实际底域 Gauss 倒根参数分别为±7。由真实 Nₙ 构造 PowerSeries.mk 形式对数 ΣNₙTⁿ/n，再作原生形式指数 substitution；逐系数导出四个几何级数，结合原生乘积、链式及常数项唯一性证明实际 zeta 的分母乘积严格等于1，从而得到原题两条有理式 (1−T)(1−7T)²(1−49T) 及 (1−T)(1−7T)(1−49T)(1+7T) 的形式逆。实际底域及二次扩域分别为64、2500和50、2500，正偶次数相同，正奇次数非分裂严格较小。两模块56个具名标准公理声明经独立导入审计严格一致。全题计一项，不宣称一般提升定理。

两个依赖闭合模块：[真实有限域纤维及射影商点数](QuadricSevenExtensionCounts.lean)、[实际形式 zeta 与配答点数](QuadricSevenExtensionZeta.lean)。

[来源索引](../../source-anchors/book-classical-number-theory/quadric-seven-extension-zeta.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-ex-quadric-seven-extension-zeta.md)。
