# 联合分布与条件化

[第四章教材](../../../../books/probability-and-statistics/04_joint_distributions_and_conditioning.md)的冻结版本为 `69d5a5392614d70295f467300a6e35ebf3988b15`。`SOURCE_INDEX.jsonl` 登记正文中 4.1–4.13 各对象的准确字节范围。正文 13 项及五道章末题解均已完成形式化。题解登记在 [`Exercises/SOURCE_MAP.md`](Exercises/SOURCE_MAP.md)。

| 原文对象 | 形式化入口 |
| --- | --- |
| 4.1、4.6 | Mathlib 的概率质量函数、坐标推送和事件独立性判据。 |
| 4.2、4.4 | `JointTables` 的行列边缘以及正质量列条件分布。归一化后的列等于原联合测度条件化再投影得到的测度。 |
| 4.3、4.5 | `SixCards` 先在六张物理牌上均匀抽样，再读出分值和颜色。两种条件方向和未出现的颜色均有具体计算。 |
| 4.7、4.8 | `JointTables` 从可数逐格质量判定独立性，从可积读数构造条件均值并与实际条件期望相认。 |
| 4.10–4.12 | `JointTables` 证明有限全期望、全方差和两项各自为零的判据。`SixCards` 验证条件均值与方差以及真实的总方差分解。 |
| 4.9 | `EqualColumnMeans` 从四个等可能样点构造原联合表，证明两组的均值和总体均值均为零，并用真实分值的单点事件判断不独立。 |
| 4.13 | `GeometricGroupMoments` 验证原几何观测。逐组分值确定，以 2 为底时均值为 3 且扩展方差发散，以 4 为底时非负期望发散。 |
