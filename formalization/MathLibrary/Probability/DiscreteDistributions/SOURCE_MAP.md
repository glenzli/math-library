# 《概率论与数理统计》第 3 章 Lean 核对

教材使用 Git 修订 `69d5a5392614d70295f467300a6e35ebf3988b15`，书册树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。本章从可数点质量出发，建立 Bernoulli、二项和几何分布。正文位置沿用原登记表，五份题解按原标识配对，整文件与闭行区间的 SHA-256 均从固定 Git 对象重取。 [第 3 章正文](../../../../books/probability-and-statistics/03_standard_discrete_distributions.md) · [配对题解](../../../../books/probability-and-statistics/SOLUTIONS.md#第三章)

| 原对象 | 完整复用 Mathlib | 完整匹配且用到新证明 | 部分匹配 | 待匹配 |
| --- | ---: | ---: | ---: | ---: |
| 第 3 章 16 个登记对象 | 4 | 12 | 0 | 0 |
| 两个非编号源码定位 | 0 | 2 | 0 | 0 |

两道例题及五道练习的题解完整匹配。两个非编号源码定位核对开头第三次才成功的概率 `4/27`，以及无限等权无法归一为概率。正文对独立记录的交事件说明由有限族独立判据覆盖，产品记录模型由联合律推送核验。无限试验序列的概率模型在正文中作为给定条件，几何结论只在该条件下使用。 [逐对象索引](SOURCE_INDEX.jsonl)

## Lean 模块

- 成功位置子集与独立 Bool 试验记录逐一对应。产品测度按成功数推送到 Mathlib 的二项 PMF，任意独立试验族由其坐标边缘得到同一结果。均值使用单次 Bernoulli 的期望，方差复用产品测度上的方差和公式。专门核对 `n=0`、`p=0` 和 `p=1` 的点质量。 [BernoulliBinomial.lean](BernoulliBinomial.lean)
- 几何模型把 Mathlib 的失败次数 `n` 平移为教材的总试验次数 `n+1`。首次成功的质量来自有限前缀独立性，归一化给出几乎必然成功。严格尾和用非负积分表示，几何均值有限。无记忆性在正质量条件事件上给出条件剩余量的推送律。反过来，零概率尾部也满足递推，正整数概率律的单位总质量排除退化的 `q=1`。 [GeometricWaiting.lean](GeometricWaiting.lean)
- 五次试验例题给出点概率 `80/243`、均值 `5/3` 和方差 `10/9`。四次全败例题由条件剩余律得到两次内成功概率 `5/9`，从最初计数的条件均值为 `7`。截尾试验在长度 `N` 的独立记录上区分作满和全败，保留正质量条件，并验证 `p=0`、`p=1` 和 `N=1`。 [ChapterThreeExamples.lean](ChapterThreeExamples.lean)
- 练习 3.1 的可数权重通过望远镜求和得到归一常数 `4`、首项质量 `2/3`、包含 `m=0` 的严格尾概率及有限绝对一阶矩 `2`。练习 3.2 在参数的严格内点确定 `p=3/7`，并在恰两次成功的正质量事件上，按六次独立试验产生的等质量记录求得 `8/15`。 [ChapterThreeExercises.lean](ChapterThreeExercises.lean)
- 练习 3.3 区分不放回的 12 个有序对与放回的 16 个有序对。不放回时两次标签的边缘同为 `1/2`，第一次标签为一时第二次的条件概率为 `1/3`，故标签不独立。放回模型是独立乘积。两种计数律、均值和方差均按各自记录核验。同一模块证明零成功边缘给出几乎必然永不成功，以及共用一份非退化 Bernoulli 记录时永不成功概率为 `1−p`。 [ChapterThreeSampling.lean](ChapterThreeSampling.lean)
- 定义 3.2 的正负贡献分别用非负积分表达。两边有限时给出普通期望，一边无穷时给出相应的扩展值，两边无穷时用 `Option.none` 表示未定义。对称重尾模型核对 `±(n+1)` 的点质量、配对贡献为零和两边调和级数分别发散。 [ChapterThreeExpectation.lean](ChapterThreeExpectation.lean)

## 验证

使用 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。六个模块在临时目录内编译，逐一重放 92 个相关声明的 `#check` 和 `#print axioms`。公理清单限于 `propext`、`Classical.choice` 和 `Quot.sound`。同册前两章的证据见 [第 1–2 章来源映射](../SOURCE_MAP.md)。

在 `formalization` 目录运行以下目标可复核本批。 [工程验证说明](../../../README.md)

```sh
lake build MathLibrary.Probability.DiscreteDistributions.ChapterThreeExamples MathLibrary.Probability.DiscreteDistributions.ChapterThreeExercises MathLibrary.Probability.DiscreteDistributions.ChapterThreeSampling MathLibrary.Probability.DiscreteDistributions.ChapterThreeExpectation
python3 verify_sources.py --index MathLibrary/Probability/DiscreteDistributions/SOURCE_INDEX.jsonl
```
