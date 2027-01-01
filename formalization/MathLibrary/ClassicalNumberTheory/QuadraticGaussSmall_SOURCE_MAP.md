# 第37章练习37.1：有限域模三与模五的真实二次 Gauss 和

[题面](../../../books/classical-number-theory/37_finite_field_gauss_sums_and_quadratic_completion.md) 65–69 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 1969–1978 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原始素数有限域 `ZMod 3`、`ZMod 5`；原生整数二次乘法特征标经真实环同态取复数值，标准加法特征标的整数代表指数恰为教材 $e^{2\pi ix/p}$。实际有限域非零平方、非平方和特征标全体值核对，原生 `gaussSum` 在全域的直接有限求和分别是 $\zeta-\zeta^2$ 及 $\zeta+\zeta^4-\zeta^2-\zeta^3$。复用 Mathlib 原生 Gauss 和平方定理，实际证明乘法特征标非平凡且为二次、加法特征标 primitive，得到具体平方 $-3,5$。真实加法指数相位配对分别给 $2i\sin(2\pi/3)$ 和 $2\cos(2\pi/5)-2\cos(4\pi/5)$。严格正虚部、正实部排除负平方根，最终具体值 $i\sqrt3,\sqrt5$。仅登记本题，通用平方公式是 Mathlib 依赖。

[来源索引](../../source-anchors/book-classical-number-theory/quadratic-gauss-small.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-dy-quadratic-gauss-small.md)。
