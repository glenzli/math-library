# 有限自旋系统的蒙特卡洛方法

同一个 Gibbs 分布可以由不同的转移核保持。只重抽一颗自旋和重抽整簇自旋，给出的单次样本分布在平稳时相同，连续记录之间的依赖却可以不同。本书用有限图上的精确方程比较这两种更新，并从同一张两点图算出哪些观测量的时间平均更稳定。

## 阅读顺序

1. [只重抽一颗自旋，怎样保留 Gibbs 分布](01_single_site_heat_bath.md)。从局部条件律构造单点热浴，证明可逆性并计算两点图的谱。
2. [先抽边再抽自旋，得到怎样的整图更新](02_swendsen_wang_transition.md)。利用已有的静态耦合构造 Swendsen–Wang 核，证明可逆性、正半定性与全状态可达。
3. [从簇估计到平稳时间平均](03_cluster_estimates_and_time_average_variance.md)。将单次条件方差分解连到成对更新的滞后协方差，比较有限次记录的方差。

[习题解答](SOLUTIONS.md)与各章题目逐题配对。阅读使用有限图、条件概率、矩阵乘法和有限和。

## 既有入口

- 《统计力学的数学基础》第二十章定理 20.2 给出 Edwards–Sokal 联合律的两个条件分布，第五章介绍两点 Ising 分布。第二十一章定理 21.1 讨论直接重抽随机簇的一条边。本册用同一静态耦合构造整图更新，并比较它诱导的边状态链。
- 《渗流理论》第十八章给出静态连通和相关的解释。《蒙特卡洛数值方法》第四十四章研究单点热浴的单调完美采样。《相变的数学》第二十八章给出 Curie–Weiss 热浴的临界扩散，第二十九章计算该连续时间扩散的平稳时间平均方差。本册第三章直接处理有限图上两条交替抽样所得的离散时间链。

## 延伸阅读

- 簇更新的原始论文见 R. H. Swendsen 和 J.-S. Wang，1987 年。[Nonuniversal Critical Dynamics in Monte Carlo Simulations](https://doi.org/10.1103/PhysRevLett.58.86)
- 自旋和边的联合表示见 R. G. Edwards 和 A. D. Sokal，1988 年。[Generalization of the Fortuin–Kasteleyn–Swendsen–Wang Representation and Monte Carlo Algorithm](https://doi.org/10.1103/PhysRevD.38.2009)

本册对应 MSC2020 的统计力学蒙特卡洛方法 82M31。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=203)

[CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)
