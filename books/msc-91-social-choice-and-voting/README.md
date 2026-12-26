# 社会选择与投票的数学

一张选票可以给所有方案排序。收齐选票后，组织者可能需要给出一张总排名，也可能只需要从某个可行名单里作出选择。两种任务都可以从相同的数学数据开始。本书用整数计数、有限有向图和有限集合研究三种处理方式，并给出足以单独复算的选票与议程。

## 阅读顺序

1. [从一张排序选票到一张总分表](01_positional_scoring.md)介绍位置计分，并把 Borda 总分化为两两比较的票数之和。
2. [多数关系成环时，有哪些候选项可以先排除](02_majority_tournaments.md)研究 Smith 集、强连通分量和 Copeland 得分。
3. [先分组再选，结果会变吗](03_agenda_and_path_independence.md)固定选票、改变议程，证明单值选择的路径独立性恰好对应固定严格次序。

[习题解答](SOLUTIONS.md)与各章的习题逐题相连。阅读只用到有限集合、实数加法和基本计数。有向路径和严格次序均在书内给出定义。

## 延伸阅读

《博弈论的数学基础》第十一章讨论多数循环、共同轴与中位峰值，第十二章讨论 Arrow 定理和决定联盟。读完本书后可用这两章继续比较偏好域限制、排序公理和多数结果。更多研究方向包括等序票、随机化规则和选票申报的策略激励。

- 多数锦标赛中的 Smith 集与 Copeland 规则，可继续查阅 Brandt 等编《Handbook of Computational Social Choice》第三章。[Tournament Solutions](https://www.cambridge.org/core/books/abs/handbook-of-computational-social-choice/tournament-solutions/BC4A5D6604DA04E8AA2F5A5781BCA0BB)
- 排序选票实现多数图的经典构造见 D. C. McGarvey，《Econometrica》21 卷 4 期，1953 年，第 608–610 页。[A Theorem on the Construction of Voting Paradoxes](https://doi.org/10.2307/1907926)
- 路径独立与次序表示的早期研究见 C. R. Plott，《Econometrica》41 卷 6 期，1973 年，第 1075–1091 页。[Path Independence, Rationality, and Social Choice](https://authors.library.caltech.edu/records/besvk-pqy14)

本册对应 MSC2020 的投票理论 91B12 与社会选择 91B14。[MSC2020 分类表](https://old.impan.pl/wydawnictwa/dla-autorow/msc2020.pdf#page=113)

[CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)
