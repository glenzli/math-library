# 数学形态学

先处理一个可完全计算的例子，再建立数学形态学的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限像素集上的膨胀与腐蚀](01_mathematical_morphology_foundations.md)
2. [有限图像的秩滤波](02_rank_filters_on_finite_images.md)
3. [灰度模板怎样把明暗起伏也纳入形态学](03_nonflat_grayscale_adjunction.md)
4. [掩膜里的亮度如何沿路径传播](04_masked_reconstruction_and_thresholds.md)
5. [删掉一个小分量，不把大分量也削瘦](05_connected_and_area_openings.md)
6. [用到背景的距离读出每一层腐蚀](06_graph_distance_transforms_and_erosion_layers.md)
7. [把前景记成带半径的骨架](07_morphological_skeletons_and_ball_reconstruction.md)
8. [边的瓶颈与连通分量的合并](08_bottleneck_paths_and_threshold_hierarchies.md)
9. [标记分水岭：哪块区域归哪个标记](09_marker_watersheds_and_rooted_forests.md)
10. [灰度连通分量树与属性开运算](10_grayscale_component_trees_and_attribute_openings.md)
11. [峰的动态高度与减高重建](11_peak_dynamics_and_h_maxima_reconstruction.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第四章把膨胀限制在掩膜内，说明它与图上的路径和连通分量如何对应。第五章用这个联系构造保留整块轮廓的开重建，再用面积在不同灰度层筛选分量。

第六章由背景距离一次读出全部腐蚀层，并区分图距离与可分离的欧氏平方变换。第七章给骨架中心保留半径，证明怎样精确重建原图，并说明局部骨架、极大球覆盖和保连通细化的区别。

第八章用带权路径构造合并层次，第九章区分标记分水岭中的无歧义区、并列区和最小根森林补全。后续可沿格值形态学及保拓扑细化继续。

第十章以灰度最大树表示超水平连通分量，并证明一般的连通属性开；第十一章用更高祖先读出峰的动态高度，精确判定减高重建中的平台与扰动门槛。
