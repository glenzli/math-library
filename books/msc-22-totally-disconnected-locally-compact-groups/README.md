# 全不连通局部紧群

给定一个单位邻域，van Dantzig 定理保证其中有一个紧开子群。若整个群紧，可以继续缩小到开正规子群，并用有限商重建原群。本书证明这两个结论，再用局部有限树的自同构群说明紧开稳定子如何出现在一个非紧而且非离散的群中。

先修是群、子群、陪集与同态，以及 Hausdorff 性、子空间与乘积拓扑、紧性、连通性。第一章完成所需的开闭分离。第二章明确调用 Tychonoff 定理的有限离散乘积情形，并从相容坐标定义逆极限。第三章从树的顶点距离和有限球进入自同构群。

## 正文

1. [怎样在邻域里找到紧开子群](01_compact_open_subgroups_and_van_dantzig.md)
2. [用有限商重建 profinite 群](02_profinite_groups_and_finite_inverse_limits.md)
3. [树自同构群的有限球与紧开稳定子](03_tree_automorphisms_and_stabilizers.md)

[习题解答](SOLUTIONS.md)

本册对应 MSC2020 的 22D05，局部紧群的一般性质与结构。[MSC2020 分类原表，22D05](https://www.impan.pl/wydawnictwa/dla-autorow/msc2020.pdf#page=34)

## 参考阅读

- 紧 Hausdorff 全不连通空间与有限离散空间的逆极限，是阅读有限群商之前的拓扑接口。[The Stacks Project，Topology，引理 5.22.2](https://stacks.math.columbia.edu/tag/08ZY)
- 从紧开子群继续读到尺度函数，可参阅 George Willis 2014 年在 Fields Institute 的第一讲，第 3–6 页从 van Dantzig 定理和正则树例子进入尺度的定义。[Fields Institute 讲义](https://www.fieldsinstitute.ca/programs/scientific/13-14/harmonicanalysis/slides/Lec1.pdf#page=4)
- 树自同构群的置换拓扑及其与局部作用的关系，可参阅 Caprace 与 De Medts 的 *Simple locally compact groups acting on trees and their germs of automorphisms*，§2。[作者公开稿，第 6 页](https://perso.uclouvain.be/pierre-emmanuel.caprace/papers_pdf/TreeGerms.pdf#page=6)
