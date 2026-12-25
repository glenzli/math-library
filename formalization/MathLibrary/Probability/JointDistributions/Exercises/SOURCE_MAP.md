# 《概率论与数理统计》第 4 章习题 Lean 核对

教材固定于 Git 修订 `69d5a5392614d70295f467300a6e35ebf3988b15`，书册树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。五道题沿用教材登记 ID，以固定修订实际的 `data-mb-exercise` 重定位。题面和题解的整文件与闭行区间 SHA-256 均取自固定 Git 字节。 [逐对象索引](SOURCE_INDEX.jsonl) · [第 4 章](../../../../../books/probability-and-statistics/04_joint_distributions_and_conditioning.md) · [题解](../../../../../books/probability-and-statistics/SOLUTIONS.md#第四章)

- 练习 4.1 构造实际的两行三列概率表，求得公共系数 `1/8`、两个边缘及两组正分母的条件质量。给定 `X=0` 时 `Y=2` 有零条件质量。给定 `Y=2` 时，定义 4.4 所需的正分母条件失败。 [ThreeColumnTable.lean](ThreeColumnTable.lean)
- 练习 4.2 的 Bool×Bool 联合律由边缘和参数 `t` 确定。每个 `t∈[1/6,1/2]` 都有实际 PMF，独立当且仅当 `t=1/3`。相等事件的概率为 `2t−1/6`，最小值 `1/6` 与最大值 `5/6` 都由相应端点 PMF 取得。 [BinaryCoupling.lean](BinaryCoupling.lean)
- 练习 4.3 用两个独立的几何失败次数构造归一化的三角形联合律，验证原题的逐格质量和两边缘。对每个正整数 `j`，给定 `Y=j` 的 `X` 均匀分布在 `1,…,j`，组均值为 `(j+1)/2`。`X` 的绝对期望为 `2`，相应的条件期望几乎处处等于 `(Y+1)/2`。`Y−X` 等于第二个失败次数，因此独立于 `X`。 [DyadicJointTable.lean](DyadicJointTable.lean)
- 练习 4.4 用选币和两次投掷的八个原子建模。按币种归一后的四个有序格都是对应的 Bernoulli 乘积。条件均值为 `1/2`、`3/2`，两个条件方差都为 `3/8`。总体均值为 `1`，总体方差为 `5/8`，对应 `3/8+1/4`。不观察币种时，两次正面边缘都为 `1/2`，交事件的概率为 `5/16`，由此判定不独立。 [CoinMixture.lean](CoinMixture.lean)
- 练习 4.5 把分组均值和方差连接到正质量观测事件上的规范化纤维矩，并核对平方风险分解。最优预测恰在每个正质量组上取组均值，零质量组的报告值任意。唯一最佳常数为总体均值，风险为总体方差。两种最小风险相等当且仅当各正质量组的均值都等于总体均值。有限值域的实响应满足证明所用的平方可积条件。 [FinitePrediction.lean](FinitePrediction.lean)

五个对象及其配对题解均完整匹配。使用 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 在临时目录完成编译，逐个重放 45 个声明的 `#check` 和 `#print axioms`。传递公理均在 `propext`、`Classical.choice` 和 `Quot.sound` 内。 [工程验证说明](../../../../README.md)

在 `formalization` 中可运行本批目标和来源重放。

```sh
lake build \
  MathLibrary.Probability.JointDistributions.Exercises.ThreeColumnTable \
  MathLibrary.Probability.JointDistributions.Exercises.BinaryCoupling \
  MathLibrary.Probability.JointDistributions.Exercises.DyadicJointTable \
  MathLibrary.Probability.JointDistributions.Exercises.CoinMixture \
  MathLibrary.Probability.JointDistributions.Exercises.FinitePrediction
python3 verify_sources.py --index MathLibrary/Probability/JointDistributions/Exercises/SOURCE_INDEX.jsonl
```
