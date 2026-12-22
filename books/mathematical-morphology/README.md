# 数学形态学

先处理一个可完全计算的例子，再建立数学形态学的定义、直观和核心工具。

当前版本为扩写中的阶段稿。

## 正文

1. [有限像素集上的膨胀与腐蚀](01_mathematical_morphology_foundations.md)
2. [有限图像的秩滤波](02_rank_filters_on_finite_images.md)
3. [灰度模板怎样把明暗起伏也纳入形态学](03_nonflat_grayscale_adjunction.md)
4. [掩膜里的亮度如何沿路径传播](04_masked_reconstruction_and_thresholds.md)
5. [删掉一个小分量，不把大分量也削瘦](05_connected_and_area_openings.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与 Math Library 的对应基础数学卷并读；先修结论在正文中明确指出。

第四章把膨胀限制在掩膜内，说明它与图上的路径和连通分量如何对应。第五章用这个联系构造保留整块轮廓的开重建，再用面积在不同灰度层筛选分量。

后续可沿以下方向继续：

1. 格值形态学
2. 距离变换
3. 骨架
