# 第34章练习34.3：判别式十二基本保持矩阵

[题面](../../../books/classical-number-theory/34_discrete_unit_logs_and_fundamental_stabilizer_generators.md) 72–76 行；[配答](../../../books/classical-number-theory/SOLUTIONS.md) 1841–1850 行；固定修订 83557766cc91383beb8d514e1de88083b5494b33。

原实际 √3 整数单模固定根矩阵经无理性严格化为 `[[r,3u],[u,r]]`，且其真实符号范数为 r²−3u²。复用此前已经验收的 `PellThree.lean` 中的 `pell_three_negative_impossible` 对符号 −1 的精确整数模三障碍；故所有实际固定根矩阵均为正范数、行列式一。大于一的特征值与真实共轭乘积一严格推出两个整数系数 r≥2,u≥1，因而实际全体固定根矩阵的特征值至少 2+√3；原参数 t=4,u=1、真矩阵 `[[2,3],[1,2]]` 达到最小值，且实际原二次型对全部实坐标保持；最小值矩阵唯一，无须平方。未登记一般循环生成定理。

[来源索引](../../source-anchors/book-classical-number-theory/three-basic-stabilizer.jsonl)；[锚](../../source-anchors/book-classical-number-theory/appendix-dl-three-basic.md)。
