# 《概率论与数理统计》第 1–2 章 Lean 核对

教材固定在 Git 修订 `69d5a5392614d70295f467300a6e35ebf3988b15`，书册树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。逐对象索引保留 33 个登记对象与 10 份配对题解的闭行区间、整文件与区间 SHA-256、原书标识及 Lean 声明。正文使用教材登记表中的位置标识，习题与题解使用原 `data-mb` 标识。Math Workspace 在固定快照识别到的 `h-*` 对象数为 0。 [逐对象索引](SOURCE_INDEX.jsonl)

| 章节 | 完整复用 Mathlib | 完整匹配且用到新证明 | 部分匹配 | 待匹配 |
| --- | ---: | ---: | ---: | ---: |
| 1 有限概率空间与条件概率 | 3 | 12 | 0 | 0 |
| 2 随机变量、期望与方差 | 7 | 11 | 0 | 0 |
| 合计 | 10 | 23 | 0 | 0 |

第一章 15 个登记对象、第二章 18 个登记对象及两章各五份配对题解均已完整匹配。正文中的附带反例与边界断言计入所属对象。 [题解](../../../books/probability-and-statistics/SOLUTIONS.md)

## Lean 模块

- 有限非负权重的归一化与实事件质量、正质量前缀的条件乘积、剔除零先验格的全概率、以正质量事件为条件的 Bayes 公式、补事件的独立性，以及有限值域上的取值事件独立判据。全概率公式允许被观察事件的质量为零。Bayes 公式按严格正的观测质量使用。 [FiniteConditioning.lean](FiniteConditioning.lean)
- 二值变量的协方差与独立性，以及 Markov 与 Chebyshev 取等号。二值结论覆盖常量和边缘概率为零或一的情形。三点结论核对点质量唯一性、可行方差和有限概率表，同时覆盖质量集中于中点及质量集中于两端。 [FiniteMoments.lean](FiniteMoments.lean)
- 练习 1.1 构造按点号赋权的六点概率空间，并核对事件的交、并、补和等权计数给出的不同结果。练习 1.2 在一至六十的实际均匀样本上，逐点检查三事件的容斥系数，以同一组交集计数得到至少满足一项及恰满足一项的概率。练习 1.5 保留非空的零质量单点，区分互斥和独立以及两种条件概率的定义域，第 (3) 问复用已有补事件判据。 [FiniteEventExamples.lean](FiniteEventExamples.lean)
- 练习 1.3 的样本是顺序选择剩余球的三个秩。五球中任意不同球的有序三元组恰有一个对应记录，每一步的秩在剩余范围内等概率。按剩余颜色数量计算转移概率，通过乘法公式与互斥顺序事件得到所需分数，给定恰有两红时第二次蓝的概率是 `1/3`。 [OrderedUrnDraws.lean](OrderedUrnDraws.lean)
- 练习 1.4 以车间标签与缺陷标志构成六格分布，证明单格质量、产量边缘和条件缺陷率后，套用全概率与 Bayes 公式。缺陷总概率为 `1/25`，后验依次为 `1/4`、`1/3`、`5/12`。三率为零时，缺陷观测的严格正分母条件失败。 [WorkshopBayes.lean](WorkshopBayes.lean)
- 定义 1.2 使用部分条件比值。正质量观测的比值与 Mathlib 条件测度及事件子空间的测度一致，子空间点权非负且总和为一。零质量观测的分子为零，部分比值无定义。例 1.3 末尾的一般性论断也已验证，包括正质量互斥事件不独立、零质量事件独立和分母严格正时的条件判据。 [EventConditioning.lean](EventConditioning.lean)
- 例 1.1 将三个球的均匀排列投影到六个不同球的有序对。两种红球边缘均为 `2/3`，交概率为 `1/3`，并概率为一。例 1.3 的放回模型是两次球号均匀律的乘积，九对含对角线，交概率为 `4/9`。两种模型的边缘相同，给定第一球红后的第二球红概率分别为 `1/2` 和 `2/3`。 [UrnReplacement.lean](UrnReplacement.lean)
- 例 1.2 从四十件编号零件均匀抽一件。甲盒三十件有三件划痕，乙盒十件有两件划痕。全概率与直接计数均给划痕概率 `1/8`，Bayes 与直接计数均给甲、乙后验 `3/5`、`2/5`。乙盒后验较其先验上升，甲盒仍更可能。 [ScratchBayes.lean](ScratchBayes.lean)
- 练习 2.1 的五点概率空间把两个零读数的质量相加，同时保留零概率的读数 5。核对值域、分布、期望 `3/8`、二阶矩 `9/8` 和方差 `63/64`。取到 5 的指标在样本点上有两个不同值，几乎处处为零，均值和方差也为零。 [DiscreteReadout.lean](DiscreteReadout.lean)
- 练习 2.2 的无放回抽样均匀取二十个不同球的有序对。两次红色指标的协方差为 `−3/50`，总次数方差为 `9/25`。放回抽样使用可含相同球的二十五个有序对的产品律，两指标独立，总次数方差为 `12/25`。 [TwoDrawMoments.lean](TwoDrawMoments.lean)
- 练习 2.4 的重复抛投使用实际 Bernoulli 乘积律，复用计数的 Binomial 推送与两矩，保留 `p=0`、`p=1` 的退化读数。把频率偏差阈值换算成次数阈值后应用 Chebyshev 不等式。对全部 `p`，偏差至少 `1/10` 的 Chebyshev 上界不超过 `1/20` 的最小样本量是 `500`。 [BernoulliTailBounds.lean](BernoulliTailBounds.lean)
- 命题 2.4 的三点反例中第二读数是第一读数的平方，协方差为零。两个零读数的联合质量为 `1/3`，两个边缘质量的乘积为 `1/9`。例题 2.1 和 2.2 使用真实的四条公平抛投记录，核对独立、复制、固定分的方差 `1/2`、`1`、`0`。在偏离均值至少一分的事件上，Chebyshev 界恰好取到 `1/2`；偏离严格超过一分的事件为空。 [ReadoutMomentExamples.lean](ReadoutMomentExamples.lean)
- 命题 2.5 和 2.6 的非严格主界沿用 Mathlib。附带声明验证 Markov 的负值反例、两界的严格尾和概率上限、Chebyshev 的开区间下界，以及零阈值与零方差的区别。只有方差和系数严格正时才能把阈值写为标准差的倍数。 [TailInequalityBoundaries.lean](TailInequalityBoundaries.lean)

[第 1 章](../../../books/probability-and-statistics/01_finite_probability_and_conditioning.md) · [第 2 章](../../../books/probability-and-statistics/02_random_variables_and_moments.md)

## 验证

工程使用 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。本批两个新模块用固定环境在临时目录编译，来源重放逐一核验本索引中 246 个不同声明的 `#check` 和 `#print axioms`。声明所用公理均在 `propext`、`Classical.choice` 和 `Quot.sound` 内。题解所处的 `SOLUTIONS.md` 自教材登记后有更新，来源与题解哈希据固定修订的实际字节和原有标识核验。

在 `formalization` 目录运行以下目标可复核本批。 [工程验证说明](../../README.md)

```sh
lake build \
  MathLibrary.Probability.FiniteConditioning \
  MathLibrary.Probability.FiniteMoments \
  MathLibrary.Probability.FiniteEventExamples \
  MathLibrary.Probability.OrderedUrnDraws \
  MathLibrary.Probability.WorkshopBayes \
  MathLibrary.Probability.EventConditioning \
  MathLibrary.Probability.UrnReplacement \
  MathLibrary.Probability.ScratchBayes \
  MathLibrary.Probability.DiscreteReadout \
  MathLibrary.Probability.TwoDrawMoments \
  MathLibrary.Probability.BernoulliTailBounds \
  MathLibrary.Probability.ReadoutMomentExamples \
  MathLibrary.Probability.TailInequalityBoundaries
python3 verify_sources.py --index MathLibrary/Probability/SOURCE_INDEX.jsonl
```
