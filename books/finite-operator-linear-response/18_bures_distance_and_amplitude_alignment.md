# 第十八章　Bures 距离与密度矩阵的幅度对齐

给定两个概率向量，可把各分量开平方，然后比较这两个长度为一的向量。密度矩阵也有正平方根，但比较非交换矩阵时，平方根不一定已经用最合适的方式对齐。允许在右侧乘幺正矩阵，既不改变它代表的密度矩阵，也在所有幅度选择中找到了距离最小的一对。辅助坐标本身的变化不应被算成状态的差异，这正是距离需要优化的部分。

## 18.1 同一个状态有许多幅度

在有限维复空间上，密度矩阵 $\rho\ge0$ 满足 $\operatorname{Tr}\rho=1$。称方阵 $W$ 为 $\rho$ 的幅度，若 $WW^*=\rho$。记 Hilbert–Schmidt 范数 $\lVert W\rVert_{\rm HS}^2=\operatorname{Tr}(W^*W)$。每个幅度的范数都是一。右乘任一幺正矩阵 $U$ 不改变 $WW^*$。

**引理 18.1（全部幅度是一条轨道）。** 每个 $\rho$ 的幅度都可以写成 $W=\sqrt\rho\,U$，这里 $U$ 可取为幺正矩阵，即使 $\rho$ 不是满秩。

**证明。** 取方矩阵奇异值分解 $W=V\Sigma Q^*$，其中 $V,Q$ 为幺正、$\Sigma$ 非负对角。则 $WW^*=V\Sigma^2V^*$，其正平方根是 $V\Sigma V^*$。令 $U=VQ^*$，便有 $\sqrt\rho\,U=W$。零奇异值不会妨碍两边完整的正交基选取，因此证明也包括奇异情形。

若把 $W$ 的矩阵元看成两个同维空间上一个向量的系数，即 $|W\rangle=\sum_{ij}W_{ij}e_i\otimes e_j$，则忽略第二个空间后留下的密度矩阵是 $WW^*$。这个读法解释了幅度的冗余：比较状态时，并不要求辅助空间中的坐标也已经对齐。

## 18.2 对齐的最优值是迹范数

**定义 18.2（根保真度与 Bures 距离）。** 令
$$
f(\rho,\omega)=\operatorname{Tr}\sqrt{\sqrt\rho\,\omega\,\sqrt\rho},
\qquad
d_{\rm B}(\rho,\omega)
=\min_{U\ \mathrm{unitary}}\lVert\sqrt\rho-\sqrt\omega\,U\rVert_{\rm HS}.
$$
这里 $f$ 是根保真度；也常把 $f^2$ 称为保真度。两种记法都存在，不能把平方混入距离公式。

**定理 18.3（幅度最优对齐）。** 对所有有限维密度矩阵，
$$
d_{\rm B}(\rho,\omega)^2=2-2f(\rho,\omega),\qquad 0\le f(\rho,\omega)\le1.
\tag{18.1}
$$
距离也等于从两条幅度轨道各取一点得到的最小 Hilbert–Schmidt 距离，且它满足度量的四条性质。

**证明。** 任取两个幅度 $\sqrt\rho\,V,\sqrt\omega\,W$，在差的右侧乘 $V^*$ 不改范数，所以两轨道的最小值可将第一边固定为 $\sqrt\rho$。令 $C=\sqrt\rho\sqrt\omega$，展开平方：
$$
\lVert\sqrt\rho-\sqrt\omega\,U\rVert_{\rm HS}^2
=2-2\operatorname{Re}\operatorname{Tr}(CU).
$$
取 $C=A\Sigma B^*$ 为奇异值分解。令 $U'=B^*UA$，则 $U'$ 可遍历幺正群，而实迹变为 $\sum_j\Sigma_{jj}\operatorname{Re}U'_{jj}\le\sum_j\Sigma_{jj}$。取 $U'=I$ 取等。这个最大值就是 $\operatorname{Tr}\sqrt{CC^*}=f(\rho,\omega)$。它非负且不超过一，后一点也由两个单位幅度的 Cauchy–Schwarz 不等式得到。

非负性和对称性由两轨道距离直接得到；紧性保证最小值取到，若最小距离为零，共同幅度给同一个 $WW^*$，故两态相同。证明三角不等式时，先对 $\rho,\omega$ 选出达到最小值的两个幅度，保留第二个为 $W_\omega$。再选 $\omega,\eta$ 的一对最优幅度，把两者同时右乘一个幺正，让其中的 $\omega$ 幅度成为 $W_\omega$（引理 18.1）。这样在同一矩阵空间里有三点，应用范数三角不等式，再对端点取最优距离即得所求。

这是有限维的幅度变分公式。这里不需要在所有辅助空间维数中再选一次；相关转移概率的背景见 [Uhlmann 的原始论文](https://doi.org/10.1016/0034-4877(76)90060-4)。

**例 18.4（交换与纯态）。** 若 $\rho,\omega$ 交换，可在同一基中对角化为概率向量 $p,q$，则
$$
f(\rho,\omega)=\sum_i\sqrt{p_iq_i},\qquad
d_{\rm B}^2=\sum_i(\sqrt{p_i}-\sqrt{q_i})^2 .
$$
若 $\rho=vv^*$ 为纯态，$\lVert v\rVert=1$，则 $\sqrt\rho=\rho$，$\rho\omega\rho=\langle v,\omega v\rangle \rho$，所以 $f(\rho,\omega)=\sqrt{\langle v,\omega v\rangle}$。若 $\omega$ 也为纯态 $ww^*$，结果变成 $|\langle v,w\rangle|$，而不是内积的实部。

## 18.3 二阶矩阵的闭式

沿用[第十七章](17_qubit_measurement_information_region_and_designs.md)的 Pauli 向量 $\boldsymbol\sigma$。设 $\rho=(I+r\cdot\boldsymbol\sigma)/2$、$\omega=(I+s\cdot\boldsymbol\sigma)/2$，其中 $r,s\in\mathbb R^3$、$|r|,|s|\le1$。

**命题 18.5（Bloch 球上的根保真度）。** 两态满足
$$
f(\rho,\omega)^2
=\frac{1+r\cdot s+\sqrt{1-|r|^2}\sqrt{1-|s|^2}}{2}.
\tag{18.2}
$$

**证明。** 对任意二阶正半定矩阵 $M$，两特征值 $\lambda_1,\lambda_2\ge0$ 给 $(\operatorname{Tr}\sqrt M)^2=\operatorname{Tr}M+2\sqrt{\det M}$。取 $M=\sqrt\rho\,\omega\sqrt\rho$，则第一项为 $\operatorname{Tr}(\rho\omega)=(1+r\cdot s)/2$，因为 Pauli 矩阵无迹且迹配对为 $2\delta_{ij}$。第二项为 $2\sqrt{\det\rho\,\det\omega}$。状态 $\rho$ 的两个特征值是 $(1\pm|r|)/2$（Pauli 反交换关系给 $(r\cdot\boldsymbol\sigma)^2=|r|^2I$），故 $\det\rho=(1-|r|^2)/4$，$\omega$ 同理。代入即得。

下一章将比较近邻态的最优幅度差。在满秩处，它的二次项给出第十四章 SLD 信息的准确倍数；在纯态边界，则不能自动沿用满秩公式。

## 习题

<div data-mb-exercise="ch18-ex01">

对 $\rho=\operatorname{diag}(3/4,1/4)$、$\omega=\operatorname{diag}(1/4,3/4)$，求 $f,d_{\rm B}^2$ 并给一个最优幺正对齐。解释交换态为何不需要改动正平方根。

</div>

<div data-mb-exercise="ch18-ex02">

令 $\rho=|0\rangle\langle0|$，$\omega=|+\rangle\langle+|$，其中 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$。求 Bures 距离平方，并与两个正平方根直接相减所得的平方范数比较。

</div>

<div data-mb-exercise="ch18-ex03">

证明 $d_{\rm B}^2=2$ 当且仅当两个密度矩阵的支撑子空间正交。可以用迹范数最优公式，而不必寻找最优幺正。

</div>

<div data-mb-exercise="ch18-ex04">

设 $\rho=vv^*$ 是纯态，$\omega$ 迹为一且严格正定。证明在固定 $\omega$ 时，使 $f(\rho,\omega)$ 最大与最小的纯态可分别从 $\omega$ 的最大与最小特征值读出；写出它们对应的 Bures 距离。

</div>

<div data-mb-exercise="ch18-ex05">

取 Bloch 向量 $r=(3/5,0,0)$、$s=(0,0,4/5)$，求 $f^2,d_{\rm B}^2$。独立计算 $\operatorname{Tr}(\rho\omega)$ 与两密度矩阵行列式，核对式（18.2）的两个来源。

</div>
