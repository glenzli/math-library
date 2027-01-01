# 第35章练习35.1：范数一的半开区间与唯一整数轨道

[题面](../../../books/classical-number-theory/35_indefinite_representation_orbits_and_finite_reduction.md) 64–68 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 1877–1885 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

真实根坐标 u=X−√2Y、v=X+√2Y，范数一时乘积一；原半开条件 1≤v<3+2√2 严格推出 0≤Y<2，精确排除 Y=1 的整数平方三，Y=0 仅保留 X=1，故半开代表唯一。复用早已验收的本地 `pell_two_fundamental` 与 Mathlib 真正的 `Pell.IsFundamental.eq_zpow_or_neg_zpow`，并证明从原 Pell.Solution₁ 2 到实际整数特殊线性群的矩阵乘法同态及其单位关系，实际矩阵字面值及逆、所有整数幂的实际矩阵列向量与 Pell 解一致；得到全部解恰为原矩阵任意整数幂作用 (1,0) 并整体变号。真实根坐标缩放与任意整数解可归一至该代表直接证明。只登记习题35.1，不假设或声称证明一般判别式轨道定理。

[来源索引](../../source-anchors/book-classical-number-theory/pell-one-orbit.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-do-pell-one-orbit.md)。
