# 《概率论与数理统计》第 1–2 章 Lean 核对

教材固定在 Git 修订 `69d5a5392614d70295f467300a6e35ebf3988b15`，书册树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。逐对象索引保留 33 个登记对象与 10 份配对题解的闭行区间、整文件与区间 SHA-256、原书标识及 Lean 声明。正文使用教材登记表中的位置标识，习题与题解使用原 `data-mb` 标识。Math Workspace 在固定快照识别到的 `h-*` 对象数为 0。 [逐对象索引](SOURCE_INDEX.jsonl)

| 章节 | 完整复用 Mathlib | 完整匹配且用到新证明 | 部分匹配 | 待匹配 |
| --- | ---: | ---: | ---: | ---: |
| 1 有限概率空间与条件概率 | 3 | 8 | 2 | 2 |
| 2 随机变量、期望与方差 | 7 | 3 | 3 | 5 |
| 合计 | 10 | 11 | 5 | 7 |

第一章五道题和第二章练习 2.3、2.5 的配对题解已完整匹配。第二章 2.1、2.2、2.4 的配对题解仍待形式化。正文的主命题与同一登记对象内的反例一起计入状态。命题 2.4、2.5 和 2.6 的主结论已对应，附带的反例或边界变体仍待核验。 [题解](../../../books/probability-and-statistics/SOLUTIONS.md)

## Lean 模块

- 有限非负权重的归一化与实事件质量、正质量前缀的条件乘积、剔除零先验格的全概率、以正质量事件为条件的 Bayes 公式、补事件的独立性，以及有限值域上的取值事件独立判据。全概率公式允许被观察事件的质量为零。Bayes 公式按严格正的观测质量使用。 [FiniteConditioning.lean](FiniteConditioning.lean)
- 二值变量的协方差与独立性，以及 Markov 与 Chebyshev 取等号。二值结论覆盖常量和边缘概率为零或一的情形。三点结论核对点质量唯一性、可行方差和有限概率表，同时覆盖质量集中于中点及质量集中于两端。 [FiniteMoments.lean](FiniteMoments.lean)
- 练习 1.1 构造按点号赋权的六点概率空间，并核对事件的交、并、补和等权计数给出的不同结果。练习 1.2 在一至六十的实际均匀样本上，逐点检查三事件的容斥系数，以同一组交集计数得到至少满足一项及恰满足一项的概率。练习 1.5 保留非空的零质量单点，区分互斥和独立以及两种条件概率的定义域，第 (3) 问复用已有补事件判据。 [FiniteEventExamples.lean](FiniteEventExamples.lean)
- 练习 1.3 的样本是顺序选择剩余球的三个秩。五球中任意不同球的有序三元组恰有一个对应记录，每一步的秩在剩余范围内等概率。按剩余颜色数量计算转移概率，通过乘法公式与互斥顺序事件得到所需分数，给定恰有两红时第二次蓝的概率是 `1/3`。 [OrderedUrnDraws.lean](OrderedUrnDraws.lean)
- 练习 1.4 以车间标签与缺陷标志构成六格分布，证明单格质量、产量边缘和条件缺陷率后，套用全概率与 Bayes 公式。缺陷总概率为 `1/25`，后验依次为 `1/4`、`1/3`、`5/12`。三率为零时，缺陷观测的严格正分母条件失败。 [WorkshopBayes.lean](WorkshopBayes.lean)

第一章正文的例 1.1、1.2 和例 1.3 等仍按原索引证据等级记录。第二章练习 2.1、2.2 的有限算例已经复算，其具体 Lean 模型待证明。 [第 1 章](../../../books/probability-and-statistics/01_finite_probability_and_conditioning.md) · [第 2 章](../../../books/probability-and-statistics/02_random_variables_and_moments.md)

## 验证

工程使用 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。本批三个新模块用固定环境在临时目录编译，来源重放逐一核验本索引中 133 个不同声明的 `#check` 和 `#print axioms`。声明所用公理均在 `propext`、`Classical.choice` 和 `Quot.sound` 内。题解所处的 `SOLUTIONS.md` 自教材登记后有更新，来源与题解哈希据固定修订的实际字节和原有标识核验。

在 `formalization` 目录运行以下目标可复核本批。 [工程验证说明](../../README.md)

```sh
lake build \
  MathLibrary.Probability.FiniteConditioning \
  MathLibrary.Probability.FiniteMoments \
  MathLibrary.Probability.FiniteEventExamples \
  MathLibrary.Probability.OrderedUrnDraws \
  MathLibrary.Probability.WorkshopBayes
python3 verify_sources.py --index MathLibrary/Probability/SOURCE_INDEX.jsonl
```
