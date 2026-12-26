# 无源线性电路的数学

先规定若干处电势，便能用电阻支路和注入电流求其余结点的电压。电容使电压带上初值，电感又使支路电流成为动态变量。三次建模使用的是同一套结点和支路方向，因而可以从电阻耗散一路追踪到储能和端口功率。

全书采用有限集总模型，理想连线上的结点等势，参数为常数，电阻、电容和电感均由书中明示的线性关系给定。数值算例使用低电压的理想参数。电压、电流、电导、电阻、电容、电感、能量和功率分别以 V、A、S、Ω、F、H、J 和 W 为单位，时间以 s 为单位。数值方程在代入所列 SI 单位后运算。读者需有限维矩阵、实对称矩阵谱分解和一阶常微分方程。

1. [给定一处电势，哪些结点电压就能确定](01_kirchhoff_node_equations_and_boundary_potentials.md) 从支路方向写出结点方程，并判定浮动分量何时有解。
2. [电容加入后，结点电压怎样随时间变化](02_rc_matrix_evolution_and_storage.md) 从电容支路得到 RC 矩阵方程，再用储能与谱分解计算衰减。
3. [电感与电容交换的能量怎样从端口计算](03_rlc_damping_and_port_passivity.md) 把电感电流纳入状态，检查串联 RLC 的阻尼、端口无源性和无损共振。

接地电阻图的消元问题可接到[《多重网格方法》第八章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/multigrid-methods/08_harmonic_elimination_on_grounded_graphs.md)。抽象无源系统的互连和功率平衡见[《控制理论的数学基础》第十章](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/mathematical-control/10_passive_coupling_and_energy_balance.md)。每章五道习题的完整推导见[习题解答](SOLUTIONS.md)。

## 多端口续读

以电流注入和电压读取共用的端口矩阵为起点，可以从纯电阻互易关系继续追到 RC 阻抗的模态。

4. [在一个端口注流，另一个端口怎样读电压](04_reciprocity_and_resistive_multiports.md) 推出电阻多端口阻抗的对称性与零方向，并处理浮动分量。
5. [端口从哪些 RC 模态读到留数](05_rc_driving_point_impedance_and_residues.md) 求驱动点和交叉阻抗的各项留数，以及奇异电容矩阵造成的常量项。

## 一端口的 RC 实现

知道阻抗以后，可以反过来确定一组实现它的元件。下面两章从同一类有理阻抗分别得到串联支段与梯形网络，并逐项证明元件参数为正。

6. [怎样用电阻与电容实现给定的阻抗](06_foster_realization_for_rc_impedance.md) 从极点与留数读出并联 RC 支段，确定实轴上零点的分布。
7. [从阻抗的高频项逐段取出梯形网络](07_cauer_rc_ladder_extraction.md) 每次用高频项确定一个串联电阻和一个接地电容，直至剩余部分为常电阻。
