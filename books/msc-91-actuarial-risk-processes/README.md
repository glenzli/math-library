# 精算风险过程的数学

把保费流写成随时间均匀增加的余额，把赔付写成随机时刻的向下跳跃，就能提出两个不同的问题。一是某个期限内余额会不会先跌破零，二是第一次跌破发生在什么时候。本书只用合成参数研究这个概率模型中的连续时间首过及折现变换。

## 阅读顺序

1. [赔付次数和单次金额怎样共同改变余额](01_compound_claims_and_reserve.md)从复合泊松赔付的矩与生成函数建立保费漂移及破产事件。
2. [有限期限内，怎样界定余额跌破零的概率](02_finite_horizon_lundberg_bound.md)在连续时间中构造指数鞅，证明有界停止和随期限变化的 Lundberg 上界。
3. [赔付具有记忆无关性时，怎样读出破产时刻](03_exponential_overshoot_and_discounted_ruin.md)在指数赔付模型中证明时间加权的超调公式，求折现首过变换和给定破产时的平均首过时间。

各章的[习题解答](SOLUTIONS.md)包含完整推导。先修内容为条件期望、泊松分布、指数分布和基本微积分。

## 既有入口与模型关系

- 《点过程》第六章“泊松过程的 Laplace 泛函与随机和”（books/point-processes/06_poisson_laplace_functional_and_integrals.md）给出一般泊松随机和。本册把其定时时刻的统计量用于余额与保费漂移。
- 《排队论》第十七章“极长等待的罕见程度由哪一段越界决定”（books/queueing-theory/17_exponential_tilting_and_waiting_overshoot.md）的命题 17.1、定理 17.2 与 §17.3 给出嵌入随机游走的指数界、越界余量和 M/M/1 精确尾概率。在本册的到达时刻 $T_j$，净赔付每步的增量为 $X_j-c(T_j-T_{j-1})$。令服务工作量为 $X_j$、以工作单位计的间隔为 $c(T_j-T_{j-1})$，就得到同一最大值问题。本册把最终破产概率放在折现率趋零的边界，主体是保留日历时刻后的有限期限和折现首过。

## 延伸阅读

- 集体风险模型与基础破产理论可参照 Kaas、Goovaerts、Dhaene 与 Denuit 的教材第 3、4 章。[Modern Actuarial Risk Theory](https://link.springer.com/book/10.1007/978-3-540-70998-5)
- 更一般的鞅证明、复合泊松模型和有限期限破产可参照 Asmussen 与 Albrecher 的第二版专著第 II、IV、V 章。[Ruin Probabilities](https://opac.library.strathmore.edu/bib/275268)

本册对应 MSC2020 的精算数学 91G05。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=212)

[CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)
