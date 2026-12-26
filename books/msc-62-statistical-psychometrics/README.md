# 数理心理测量

两份总分相同的答卷仍可能在不同题目上答对。本书从 Rasch 模型出发，说明何时可以固定个人总分、消去能力参数，再利用答对的题目组合估计相对难度。本册由二值项目反应与条件定标切入统计在心理学中的应用，归入 MSC2020 62P15。[MSC2020 分类，第 168 页](https://msc2020.org/MSC_2020.pdf#page=168)

## 先修

第一章使用 Bernoulli 概率、独立性、条件概率和有限求和。第二章还需要对数似然的微分和矩阵二次型，二项检验的尾和可参照已建立的精确临界值计算。
[潜变量模型中的条件 Bernoulli 观测](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/latent-variable-models/01_introduction_to_latent_variable_models.md) · [二项尾和与整数临界值](https://github.com/glenzli/math-library/blob/a74ee9367bb7506b6f96834fdb3b7ebf0bf02fe2/books/msc-62-quantile-tables-and-certified-tails/01_binomial_tails_and_integer_cutoffs.md)

## 已写正文

1. [总分相同时，答对的是哪一题](01_rasch_model_and_score_conditioning.md)。从能力与难度的差定义 Rasch 模型，证明共同平移不可识别和个人总分对能力充分，并计算给定总分的答题模式。
2. [哪些难度差能从作答记录定标](02_conditional_item_calibration.md)。计算条件似然的得分和曲率，用题册交叠图判别可定标的差值，再处理两题模型的精确估计、检验与边界。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　已知题目尺度后估计个人能力 | 在有了定标题库后构造个体似然，解释原始总分、能力估计及其不确定性，以及全对和全错的边界。 |
| 04　从答对答错到分等级计分 | 由相邻类别的概率比构造部分计分模型，比较总分条件化需要的参数结构。 |
| 05　核对题目假设与连接不同题册 | 检查局部依赖、难度跨群体变化与题册之间的连接，区分定标的数学条件和实际测验的解释范围。 |

Rasch 的专著给出项目反应模型的原始背景。Andersen 的 1970 年论文从充分统计量出发研究条件极大似然及其渐近性质，并有 1971 年勘误。这里的有限样本结论均在正文中证明。
[Rasch，Probabilistic Models for Some Intelligence and Attainment Tests，1960 初版](https://www.rasch.org/models.htm) · [Andersen，1970，第 283–301 页](https://academic.oup.com/jrsssb/article/32/2/283/7027105) · [Andersen，1971 勘误](https://academic.oup.com/jrsssb/article/33/1/167/7027238)
