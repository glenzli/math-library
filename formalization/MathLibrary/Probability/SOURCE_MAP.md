# 《概率论与数理统计》第 1–2 章 Lean 核对

教材固定在 Git 修订 `69d5a5392614d70295f467300a6e35ebf3988b15`，书册树为 `a4f6b3d88c5f579c49c29480cd4d01d843c32899`。逐对象索引保留 33 个登记对象与 10 份配对题解的闭行区间、整文件与区间 SHA-256、原书标识及 Lean 声明。正文以教材登记表中的位置标识，习题与题解使用原 `data-mb` 标识。Math Workspace 在固定快照识别到的 `h-*` 对象数为 0。 [逐对象索引](SOURCE_INDEX.jsonl)

| 章节 | 完整复用 Mathlib | 完整匹配且用到新证明 | 部分匹配 | 待匹配 |
| --- | ---: | ---: | ---: | ---: |
| 1 有限概率空间与条件概率 | 3 | 3 | 3 | 6 |
| 2 随机变量、期望与方差 | 7 | 3 | 3 | 5 |
| 合计 | 10 | 6 | 6 | 11 |

10 份配对题解中，练习 2.3 和 2.5 的结论完整匹配，练习 1.5 匹配第 (3) 问，其余 7 份待匹配。正文的主命题与同一登记对象内的反例一起计入状态。命题 2.4、2.5 和 2.6 的主结论已对应，附带的反例或边界变体仍待核验。 [题解](../../../books/probability-and-statistics/SOLUTIONS.md)

## 两个 Lean 模块

- 有限非负权重的归一化与实事件质量、正质量前缀的条件乘积、剔除零先验格的全概率、以正质量事件为条件的 Bayes 公式、补事件的独立性，以及有限值域上的取值事件独立判据。条件概率在教材中以分母严格正为定义域，Mathlib 的条件测度在零质量处延拓为零测度。第三个公式允许被观察事件质量为零，第四个公式要求严格正。 [FiniteConditioning.lean](FiniteConditioning.lean)
- 二值变量的协方差与独立性，以及 Markov 与 Chebyshev 取等号。二值结论覆盖常量和边缘概率为零或一的情形。三点结论核对点质量唯一性、可行方差和有限概率表，同时覆盖质量集中于中点及质量集中于两端。 [FiniteMoments.lean](FiniteMoments.lean)

无放回试验在不同球的有序对或有序三元组上均匀，有放回试验允许相同球多次进入记录。纸面例题 1.1、1.3 与练习 1.2、1.3、2.1、2.2 的有限计数和分数已另用精确算术复算，其具体模型保留相应的 Lean 待匹配或部分匹配状态。 [第 1 章](../../../books/probability-and-statistics/01_finite_probability_and_conditioning.md) · [第 2 章](../../../books/probability-and-statistics/02_random_variables_and_moments.md)

## 验证

工程使用 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。两个模块用固定环境在临时目录编译，来源重放逐一核验 83 个声明的 `#check` 与 `#print axioms`。声明所用公理均在 `propext`、`Classical.choice` 和 `Quot.sound` 内。题解所处的 `SOLUTIONS.md` 自教材登记后又有更新，本索引的题解哈希据固定修订的实际字节和原有标识重新提取。

在 `formalization` 目录运行以下目标可复核本批。 [工程验证说明](../../README.md)

```sh
lake build MathLibrary.Probability.FiniteConditioning MathLibrary.Probability.FiniteMoments
python3 verify_sources.py --index MathLibrary/Probability/SOURCE_INDEX.jsonl
```
