# 低雷诺数游动的数学

一个物体在黏性流体里改变形状，即使合外力为零，物体的参考点仍可以移动。一次展开接一次收拢，运动可能全部抵消。若两种形变交错进行，最后的形状和初始形状可以相同，位置却已经改变。

本册先在 Stokes 模型中把无外力条件写成矩阵方程，再证明单个区间形状坐标的往返运动定理，最后用两个形状坐标的阻力模型计算闭合路径的净位移。读者可以逐步看出，哪些结论来自流体的线性方程，哪些还需要形状空间和阻力模型的具体结构。

先修为线性代数、常微分方程、初步向量分析与多元微积分。第三章在平面上使用 Green 公式。

1. [黏性流动怎样把形变变成位移速度](01_stokes_reciprocity_and_force_free_motion.md)
2. [往返形变为何回到原位](02_kinematic_reversibility_and_shape_cycles.md)
3. [怎样从形状回路算出净位移](03_shape_loop_displacement_and_area.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册可作为 MSC2020 76Z10 中低雷诺数游动理论的入门。 [MSC2020 分类表，第 193 页](https://msc2020.org/MSC_2020.pdf#page=193)

Purcell 提出了理解运动学可逆性的经典问题。 [Life at Low Reynolds Number](https://doi.org/10.1119/1.10903)

Shapere 与 Wilczek 用形状空间描述了更一般的游动运动学。 [Geometry of Self-Propulsion at Low Reynolds Number](https://doi.org/10.1017/S002211208900025X)
