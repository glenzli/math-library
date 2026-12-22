# 度量几何

用有限网格记录一条线段，网越密，能看清的距离就越多。如果空间本身也在变化，怎么判断这些距离会拼成一个共同的极限？本书从 Gromov–Hausdorff 距离与对应失真开始，建立紧度量空间的收敛判据，再由曲线长度和中点构造说明最短路何时存在；再用 CAT(0) 三角形比较研究最近点、等距作用的固定点和 GH 极限，最后用平方距离不等式研究重心与随机平均。先修为度量空间的紧致性、完备性和实分析中的连续性。

当前版本为扩写中的阶段稿。

## 正文

1. [用有限网格逼近整条度量线段](01_introduction_to_metric_geometry.md)
2. [不放进共同空间也能比较两种形状](02_gh_correspondence.md)
3. [紧度量空间何时有收敛子列](03_gh_completeness_and_precompactness.md)
4. [从中点构造最短路](04_length_spaces_and_geodesic_limits.md)
5. [用欧氏三角形判断距离弯向哪里](05_cat0_triangle_comparison.md)
6. [最近点、固定点与 CAT(0) 极限](06_cat0_convexity_and_limits.md)
7. [把概率分布的重心从欧氏空间搬到树上](07_cat0_barycenters_and_transport_contraction.md)
8. [重心上的 Jensen 不等式与逐点平均](08_cat0_jensen_and_inductive_means.md)

9. [带基点的 Gromov–Hausdorff 极限](09_pointed_gromov_hausdorff_limits.md)
10. [带基点紧性：让局部极限组成一个空间](10_pointed_compactness_and_geodesic_limits.md)
11. [换成球面三角形以后，比较要加哪道长度限制](11_spherical_triangle_comparison_and_cat_one.md)
12. [球面的小范围里还能投影和求重心吗](12_nearby_projections_and_barycenters_in_cat_one.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

第九、十章将紧 GH 比较推广到适当测地空间上的逐根球比较，并用局部网数证明紧性与 CAT(0) 极限稳定性。第十一、十二章改用球面模型，证明 CAT(1) 的中点判据，并用半球尺度研究投影与重心。后续可用双曲平面比较负曲率模型。

对照阅读：Anton Petrunin，[Lectures in Metric Geometry](https://anton-petrunin.github.io/metric-geometry/tex/lectures.pdf)，第 1 讲（拼接、测地线与长度空间）和第 5 讲（GH 空间与紧性）；Mikhail Gromov，[Metric Structures for Riemannian and Non-Riemannian Spaces](https://link.springer.com/book/10.1007/978-0-8176-4583-0)。

对照阅读：Martin R. Bridson、André Haefliger，[Metric Spaces of Non-Positive Curvature](https://link.springer.com/book/10.1007/978-3-662-12494-9)，第二部分第 1–2 章（CAT(0) 比较、投影与等距作用）。
