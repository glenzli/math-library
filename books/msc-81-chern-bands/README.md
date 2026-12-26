# 两能带模型的 Chern 数与霍尔响应

一个周期的二维两能带模型，在每个动量点都给出一个二维 Hermite 矩阵。即使可以在任意小邻域选出平滑的本征向量，沿整个动量环面做同样的选择也可能失败。由各点谱投影计算的曲率能够记录这个障碍；它在环面上的积分又出现在独立粒子模型的霍尔响应里。

本册从 Pauli 矩阵的投影公式开始，在一个正则值处数逆像来计算 Chern 数，最后把横向响应的带间矩阵元写成同一个曲率。先修为复线性代数、多元微积分与 Stokes 公式。第三章以完全占据的孤立下能带和给定的静态线性响应公式为模型。

1. [怎样用谱投影计算 Berry 曲率](01_band_projectors_and_berry_curvature.md)
2. [一个整数怎样区分能带](02_chern_number_degree_and_gap.md)
3. [完全占据时的横向响应](03_filled_band_hall_response.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册是 MSC2020 81V70 中独立粒子整数霍尔效应的一个数学入口。 [MSC2020 分类表，第 200 页](https://msc2020.org/MSC_2020.pdf#page=200)

第三章的能带积分与整数霍尔电导关系可参见 TKNN 论文。 [Quantized Hall Conductance in a Two-Dimensional Periodic Potential](https://doi.org/10.1103/PhysRevLett.49.405)

第二章采用与 Qi、Wu、Zhang 工作相关的两带方格模型来手算相图。 [Topological Quantization of the Spin Hall Effect in Two-Dimensional Paramagnetic Semiconductors](https://doi.org/10.1103/PhysRevB.74.085308)
