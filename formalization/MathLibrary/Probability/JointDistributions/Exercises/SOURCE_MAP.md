# 《概率论与数理统计》第 4 章练习 4.2、4.4 Lean 核对

教材固定于 Git 修订 `69d5a5392614d70295f467300a6e35ebf3988b15`，书册树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。两个题面沿用教材登记 ID，以固定修订实际的 `data-mb-exercise` 重定位。题面、题解的整文件与闭行区间 SHA-256 均取自固定 Git 字节。 [逐对象索引](SOURCE_INDEX.jsonl) · [第 4 章](../../../../../books/probability-and-statistics/04_joint_distributions_and_conditioning.md) · [题解](../../../../../books/probability-and-statistics/SOLUTIONS.md#第四章)

- 练习 4.2 的 Bool×Bool 联合律由边缘和参数 `t` 确定。每个 `t∈[1/6,1/2]` 都有实际 PMF，独立当且仅当 `t=1/3`。相等事件的概率为 `2t−1/6`，最小值 `1/6` 与最大值 `5/6` 都由相应端点 PMF 取得。 [BinaryCoupling.lean](BinaryCoupling.lean)
- 练习 4.4 用选币和两次投掷的八个原子建模。按币种归一后的四个有序格都是对应的 Bernoulli 乘积。条件均值为 `1/2`、`3/2`，两个条件方差都为 `3/8`。总体均值为 `1`，总体方差为 `5/8`，对应 `3/8+1/4`。不观察币种时，两次正面边缘都为 `1/2`，交事件的概率为 `5/16`，由此判定不独立。 [CoinMixture.lean](CoinMixture.lean)

两个对象及其配对题解均完整匹配。使用 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 在临时目录完成编译，逐个重放 17 个声明的 `#check` 和 `#print axioms`。传递公理均在 `propext`、`Classical.choice` 和 `Quot.sound` 内。 [工程验证说明](../../../../README.md)

在 `formalization` 中可运行本批目标和来源重放。

```sh
lake build MathLibrary.Probability.JointDistributions.Exercises.BinaryCoupling MathLibrary.Probability.JointDistributions.Exercises.CoinMixture
python3 verify_sources.py --index MathLibrary/Probability/JointDistributions/Exercises/SOURCE_INDEX.jsonl
```
