# 叶状结构与叶回路

在平面上画一族平行直线，局部可以沿一条线走，也可以横着换线。把平面按整数平移卷成环面后，相同的局部规则却会给出截然不同的轨迹，有的绕几圈便闭合，有的穿过环面的每个开集。即使一条叶闭合，沿它携带附近的横截点走一圈，横截点也可能被移到新位置。

本书选取 [MSC 2020 的 53C12](https://msc2020.org/MSC_2020.pdf#page=140) 与 [57R30](https://msc2020.org/MSC_2020.pdf#page=153) 中的光滑叶状结构。先修为光滑坐标、切空间、逆函数定理及圆周的模整数坐标。《接触几何》第八章研究精确辛映射的 Reeb 返回及接触悬挂，第九章研究主圆丛联络沿底空间回路的平行移动。本书从叶图和叶内路径出发，考察沿一条闭叶对横截坐标所作的搬运。

## 正文

1. [从叶片拼出环面上的叶](01_foliation_charts_and_torus_leaves.md)。定义沿叶与横截坐标，证明环面直线叶的闭合和稠密性，给出无法由叶片实现的平面场。
2. [把圆上的回位映射变成叶回路](02_suspension_and_holonomy.md)。构造映射环面，在固定粘合方向下计算首返映射和沿闭叶的映射芽，比较恒等、旋转和具有非平凡固定点的情形。

两章各有五道练习及[详细解答](SOLUTIONS.md)。

## 参考与后续单元

- 叶图、横截片、holonomy 及悬挂的背景可见 §1.1.3、§1.2 与例 1.8。本书给出环面稠密性的直接证明，以及光滑悬挂商和正向首返的完整计算。[Danny Calegari, *Chapter 4: Taut Foliations*, 2024, PDF pp. 3–4](https://math.uchicago.edu/~dannyc/courses/foliations_2016/foliations_notes.pdf#page=3)
- 后续可从 Frobenius 定理的向量场判据出发，研究对合分布、一般叶内同伦下的 holonomy 及闭叶附近的稳定性。Frobenius 定理与一般 holonomy 的同伦不变性可先对照讲义 §1.1.1 和 §1.2。[Calegari 讲义，PDF pp. 2–3](https://math.uchicago.edu/~dannyc/courses/foliations_2016/foliations_notes.pdf#page=2)

许可协议采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/)。
