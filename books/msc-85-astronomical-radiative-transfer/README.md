# 天体辐射输运的数学

从大气内部和外部射入的光，怎样经过吸收和发射到达另一侧？从角分辨强度取平均之后，还能否仅由通量决定温度？本书用平行有限板层逐步建立方向解、角矩方程和灰层平衡，明确区分精确输运关系与所选的角度近似。

读者需要一阶常微分方程、基本积分与不等式。采用 SI 单位，材料静止，只考虑真实吸收及各向同性发射。前两章在固定频率下讨论，第三章才加入灰吸收与局部热力学平衡下的频率积分。数值例子使用归一化的合成数据。

## 正文

1. [同一层气体，为什么斜着看更厚](01_optical_depth_and_finite_slab_transfer.md)。从传播方向与竖直光学深度出发，证明有限板层的双侧入射解与掠射极限。
2. [平均强度和通量还缺哪一项角度信息](02_angular_moments_and_two_stream_closure.md)。推导精确角矩方程，用实际板层解展示二阶角矩的不确定性，并建立两流模型。
3. [灰层平衡的温度曲线怎样从边界确定](03_grey_radiative_equilibrium_in_a_finite_slab.md)。证明有限两流灰层的唯一解，比较不同角度边界条件给出的温度常数。

[习题解答](SOLUTIONS.md)

## 延伸阅读

- 平行层传输方程、方向积分解与连续角矩见 §4.1。[Rutten，《Radiative Transfer in Stellar Atmospheres》](https://www.bartol.udel.edu/~owocki/phys633/RuttenNotes.pdf)
- 灰大气、频率积分和辐射平衡见 §4.6.1。[Dullemond，Radiative Transfer 讲义](https://www.ita.uni-heidelberg.de/~dullemond/lectures/radtrans_2013/Chapter_4_part2.pdf#page=21)
- 采用连续角矩与各向均匀的出射半球所得的边界常数，见式 (12)–(17)。[Jura，Stellar Atmospheres，第 14 讲](https://crossfield.ku.edu/A691_2024B/Jura_Radiation_l14.pdf)

书稿采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可。
