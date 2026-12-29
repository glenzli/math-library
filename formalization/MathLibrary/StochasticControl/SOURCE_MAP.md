# 《随机控制》第一章 Lean 核对

教材使用 Git 修订 `83557766cc91383beb8d514e1de88083b5494b33`，书册树为 `0f37e2ce272456dfd526ce9be38163de4c189465`。范围是有限期决策、Bellman 递推、两轮维护算例及三道配对习题。 [第一章正文](../../../books/stochastic-control/01_introduction_to_stochastic_control.md) · [第一章题解](../../../books/stochastic-control/SOLUTIONS.md#第一章)

| 原对象 | 新证明或构造 | 全部复用 Mathlib | 部分匹配 |
| --- | ---: | ---: | ---: |
| 定义 1.1、定义 1.2、命题 1.3、例题 1.4、练习 1.1、1.2、1.5 | 7 | 0 | 0 |

反例 1.5、练习 1.3 和 1.4 待后续批次核对。索引保留正文及三份题解的原始闭行区间、文件和区间的 SHA-256、原题答标识及 Lean 声明的传递公理。 [逐对象索引](SOURCE_INDEX.jsonl) · [稳定来源锚](../../source-anchors/book-stochastic-control/01-finite-horizon.md)

## 有限期模型

用阶段列表表示时变转移和动作集，列表的任意后缀表示从对应时刻出发。策略树为每个可行动作与下一状态保留各自的后续策略。对记录概率展开动作和转移的乘积，核对总质量、动作边缘、给定正质量历史和动作的条件转移，以及累计成本的期望。空阶段列表对应终端，策略仍可在零概率历史上指定规则。 [FiniteHorizon.lean](FiniteHorizon.lean)

每一步的最小值由有限非空动作集取得。任意逐步取到最小值的确定性 Markov 表，在所有状态和阶段的起点都达到最优价值。累积 Bellman 差的期望给出任意历史策略的最优性差值，只在可达历史的正概率动作上要求差值为零。 [FiniteHorizon.lean](FiniteHorizon.lean)

维护模型核对迟修规则、各轮价值、直接期望账本、首轮费用阈值、事先混合与反馈的比较，以及改动不可达历史的后果。 [Maintenance.lean](Maintenance.lean)

## 复核

在 `formalization/` 中使用 Lean `4.29.1` 与清单固定的 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`，只构建本批模块并重放来源和传递公理检查。

```sh
lake build MathLibrary/StochasticControl/FiniteHorizon.lean MathLibrary/StochasticControl/Maintenance.lean
python3 verify_sources.py --index MathLibrary/StochasticControl/SOURCE_INDEX.jsonl
```
