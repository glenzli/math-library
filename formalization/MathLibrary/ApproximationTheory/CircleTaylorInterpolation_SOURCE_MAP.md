# Approximation theory — Ch.65 exact circle interpolation source map

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Two exact groups: §65.4 and paired exercise4 only. Actual inverse DFT interpolation, genuine uniqueness on arbitrary N nodes, shorter counterexample, geometric Taylor coefficients and exact DFT alias, actual example P3 and all roots. Earlier 65.1–3 and ex1/2/3/5 reused, no duplicate count. No shared entry change.

- 81–99 theorem h-d86a4b0187c03374: 实际 N 个互异圆周采样点的唯一完整 DFT 插值多项式（包括带任意噪声的数据），低阶截断不必逐点插值；真实解析 f(z)=1/(1−z/L) 的 Cauchy Taylor 系数及精确混叠公式。 实际有限逆 DFT 逐项消去半径因子，交换两重有限和用真实 u_orth 恢复每节点数据。节点由实际 primitive root 幂单射，Lagrange 真实插值唯一；低阶截断给出 X^{m+1} 的零恢复反例。实际几何函数闭盘全纯、真正 ofScalars FormalMultilinearSeries 和 HasFPowerSeriesOnBall，标准唯一性识别自身 Cauchy 系数；复用严格 u_alias_raw 和实际复几何级数求和得公倍率。
- 121–125 exercise h-482ff157baed5891: 真实 f(z)=1/(1−z/3) 的 N=3,r=1 系数27/26、9/26、3/26；实际二次插值多项式 P(z)=(27+9z+3z²)/26，在任意 z³=1 处与 f 相等。 由真实几何混叠等式对三项精确复有理数计算，并构造实际 xInterp=明示 xP3；逐项 eval 后用 ring 证明整函数多项式恒等式 (1−z/3)P(z)=(1−(z/3)^3)/(1−1/27)，在 z³=1 处右侧为1、分母非零；真实 primitive root 幂都满足 z³=1。
