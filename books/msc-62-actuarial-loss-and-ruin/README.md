# 精算损失与破产概率

先由笔数和单笔金额计算一期总损失，再把每期损失放入准备金过程，研究余额第一次跌破零的概率。全书数据均为虚构的整数单位，所属分类是 MSC2020 62P05 的精算统计。[MSC2020 分类，第 168 页](https://msc2020.org/MSC_2020.pdf#page=168)

## 先修

第一章用到离散分布、条件期望及幂级数的乘积和求导。第二章使用给定过去的条件期望和随机游走的一步分解。超鞅的有限时刻停止估计在正文中直接证明。
[标准离散分布](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/probability-and-statistics/03_standard_discrete_distributions.md) · [泊松过程的随机和](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/point-processes/06_poisson_laplace_functional_and_integrals.md) · [指数超鞅与越界](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/martingale-theory/07_exponential_supermartingales_and_azuma.md)

## 已写正文

1. [从当期笔数算到总损失](01_aggregate_losses_and_panjer_recursion.md)。从随机和的生成函数推导复合 Poisson 的零损失、均值和方差，再逐格计算 Panjer 系数。
2. [准备金第一次跌破零](02_discrete_reserve_and_ruin.md)。对离散期末余额证明 Lundberg 上界，求两值步长的精确破产概率，并用重尾损失检验指数矩假设。

[习题解答](SOLUTIONS.md)

## 后续阅读顺序

| 拟写章 | 从已建立的结果出发要解决的问题 |
| --- | --- |
| 03　更多笔数模型与金额变换 | 将递推推广到可用相邻质量比描述的笔数分布，考察截断或变换单笔金额怎样改变总损失。 |
| 04　从逐期结清到连续到达 | 用 Poisson 到达时间或一般更新间隔建立连续时间风险过程，比较期末检查与实时越界事件。 |
| 05　有限时域与最终破产 | 从一步递推进入破产概率的更新方程，比较精确计算、截断误差和不同尾部假设下的界。 |

Panjer 原文讨论了更广的可递推笔数分布。连续时间的经典破产问题可接读 Asmussen 与 Albrecher 的专著。[Panjer，1981，ASTIN Bulletin 12，22–26](https://doi.org/10.1017/S0515036100006796) · [Asmussen 与 Albrecher，Ruin Probabilities，第 2 版](https://books.google.com/books?id=RBDWXkr3O_wC)
