# 第七十二章　精细 Kato 不等式与极小曲面的 Ricci 度量

一般张量的范数梯度由其协变导数的范数控制。对于常曲率环境中的极小超曲面，第二基本形式具有迹零约束，其一阶协变导数由 Codazzi 方程而全对称。这些代数条件给出精细 Kato 不等式；在二维情形该不等式成为等式，并结合 Simons 恒等式导出曲率重新定标后的局部平坦度量。

## 72.1 精细 Kato 不等式的点态代数证明

沿用第七十章的常曲率环境 $\kappa$、维数 $m\ge2$、双侧极小超曲面及形算子 $A$。写 $a=|A|=\sqrt S$。先在 $a>0$ 的一点计算，选该点的正交规范主标架，满足 $A_{ij}=\lambda_i\delta_{ij}$。记 $T_{ijk}=\nabla_k A_{ij}$。Codazzi 与 $A$ 的对称性给 $T$ 的三个指标全对称，迹零条件求导给 $\sum_i T_{iik}=0$。

在该点 $a>0$ 时范数光滑，故可用真实的协变导数计算 $\partial_k a$。选主标架仅用于固定点的代数计算，不要求在邻域内对角化或对主曲率函数求导。

对于每个固定 $k$，记 $x_i=T_{iik}$，则
$$
 \partial_k a=\frac{\sum_i\lambda_i x_i}{a},
 \qquad
 (\partial_k a)^2\le \sum_i x_i^2 .
$$
另一方面 $\sum_i x_i=0$，所以
$$
 x_k^2=\left(\sum_{i\ne k}x_i\right)^2
          \le(m-1)\sum_{i\ne k}x_i^2,
 \qquad
 x_k^2\le\frac{m-1}{m}\sum_i x_i^2 .
$$
在 $|\nabla A|^2=\sum_{i,j,k}T_{ijk}^2$ 中，将至少含两个相同指标的项按重复指标 $i$ 和剩余指标 $k$ 分组。当 $i\ne k$ 时，每个 $T_{iik}^2$ 具有三种排列；三个指标相等时，$T_{kkk}^2$ 仅出现一次。三个指标两两不同的各项非负，可舍去。于是
$$
 \begin{aligned}
 |\nabla A|^2
 &\ge\sum_k \left(T_{kkk}^2+3\sum_{i\ne k}T_{iik}^2\right)\\
 &=\sum_k\left(3\sum_i T_{iik}^2-2T_{kkk}^2\right)\\
 &\ge\left(1+\frac2m\right)\sum_{i,k}T_{iik}^2
 \ge\left(1+\frac2m\right)|\nabla a|^2 .
 \end{aligned}
 \tag{72.1}
$$
式 (72.1) 称为精细 Kato 不等式，系数 $1+2/m$ 由迹零约束和全对称指标的重数确定，而非额外的曲率正性条件。后面的习题将证明该系数相对于所用点态代数假设是锐的。

所有估计只用迹零向量上的 Cauchy–Schwarz 以及 $T$ 的全对称性；三个指标两两不同时的项被舍弃。因此习题给出的代数等号例只能说明所用代数约束下的最优系数，不自动证明所有这样的点态数据可实现于实际极小超曲面。

## 72.2 范数的 Simons 型不等式及正则化

在 $a>0$ 的开集上，$\tfrac12\Delta a^2=a\Delta a+|\nabla a|^2$。由 (70.3) 与 (72.1)，
$$
 \boxed{a\Delta a\ge \frac2m|\nabla a|^2+(m\kappa-a^2)a^2.}
 \tag{72.2}
$$
为了在后续积分中不避开 $a=0$ 的点，令 $a_\epsilon=\sqrt{S+\epsilon^2}$，其中 $\epsilon>0$。在 $a>0$ 处，$\nabla a_\epsilon=(a/a_\epsilon)\nabla a$；在 $a=0$ 处，$\nabla S=2\langle\nabla A,A\rangle=0$，故 $\nabla a_\epsilon=0$。这样 (72.1) 的右侧可在全流形改成 $\nabla a_\epsilon$，而 $\tfrac12\Delta(a_\epsilon^2)=\tfrac12\Delta S$。故有全局光滑不等式

在 $a>0$ 处，$|\nabla a_\epsilon|\le|\nabla a|$；而 $a=0$ 处 $\nabla a_\epsilon=0$。故全局仍有 $|\nabla A|^2\ge(1+2/m)|\nabla a_\epsilon|^2$，将此代入 $\tfrac12\Delta S=a_\epsilon\Delta a_\epsilon+|\nabla a_\epsilon|^2$ 即为 (72.3)。
$$
 a_\epsilon\Delta a_\epsilon
   \ge\frac2m|\nabla a_\epsilon|^2+m\kappa S-S^2 .
 \tag{72.3}
$$
特别地，当 $\kappa=0$ 时，可进一步用 $\frac2m|\nabla a_\epsilon|^2-a_\epsilon^4$ 作为右端的下界，因而下一章可直接使用含零点的正则化曲率函数构造试探函数。该正则化估计适用于整个流形。

## 72.3 二维等号与局部平坦的 Ricci 度量

令 $m=2$。此时没有三个指标全不同的情况，并且每个迹零二分量向量 $x$ 有 $x_1=-x_2$，所以前一节对 $x_k^2$ 的估计必取等。主曲率向量 $(\lambda_1,\lambda_2)$ 同样迹零且在 $a>0$ 时非零，故 Cauchy–Schwarz 也取等。因此在 $a>0$ 处 $\lvert\nabla A\rvert^2=2\lvert\nabla a\rvert^2$，(72.2) 成为等式。

由 Gauss 方程，极小曲面的两主曲率相反，所以 $K=\kappa-a^2/2$，其中 $K$ 为内在 Gauss 曲率。对数求导给
$$
 \Delta \log a=\frac{a\Delta a-|\nabla a|^2}{a^2}
             =2\kappa-a^2=2K .
 \tag{72.4}
$$
定义只在 $a>0$ 的开集上存在的度量 $\widehat g=a g$。第十八章或第二十四章的曲面保角曲率公式给
$$
 \widehat K=a^{-1}\left(K-\tfrac12\Delta_g\log a\right)=0 .
$$
因此重新定标的度量局部平坦。当环境为 Euclidean 空间时，$K=-a^2/2<0$，(72.4) 等价于 $\Delta\log(-K)=4K$。这是由极小条件导出的 Ricci 型条件，刻画原曲面度量与局部平坦度量之间的精确保角关系。当 $a=0$ 时，$\widehat g$ 退化，不再为 Riemann 度量，故上述平坦性结论仅适用于非零曲率范数的开集。

这只是一条局部平坦性恒等式，并不保证 $\widehat g$ 在非零集上完备或全局等距于某一平坦区域；在零集附近，它的退化及拓扑结构需另行分析。

## 习题

<div data-mb-exercise="ch72-ex01">

**练习 72.1。** 在 $m$ 维 Euclidean 向量空间中，取迹零对角矩阵 $A=\operatorname{diag}(m-1,-1,\ldots,-1)$。构造全对称、各次缩并迹为零的三阶张量 $T$，使 (72.1) 中的代数估计取等。由此说明仅靠这两项代数约束不能提高系数。

</div>

<div data-mb-exercise="ch72-ex02">

**练习 72.2。** 证明 $a_\epsilon$ 在任一相对紧坐标域上收敛至 $a$ 于 $H^1$；具体说明其梯度逐点极限及一个与 $\epsilon$ 无关的上界。

</div>

<div data-mb-exercise="ch72-ex03">

**练习 72.3。** 在第六十九章的悬链面上，用 $a=\sqrt2/(c\cosh^2s)$ 直接验证 (72.4)，并显式写出平坦的 $\widehat g$。

</div>

<div data-mb-exercise="ch72-ex04">

**练习 72.4。** 设闭连通定向极小曲面处处 $a>0$。用 (72.4) 和 Gauss–Bonnet 说明它的 Euler 示性数及亏格受到什么限制。若 $a$ 在某些点为零，为什么这条直接积分证明不再成立？

</div>

<div data-mb-exercise="ch72-ex05">

**练习 72.5。** 在 Euclidean 空间的极小超曲面上，证明单位法向 $n$ 满足 $\Delta_g n=-|A|^2 n$。若存在一个常环境向量 $b$ 使 $w=\langle n,b\rangle>0$ 处处成立，再证明对任意内部紧支撑光滑实函数 $\phi$，
$$
 \int_M(|\nabla\phi|^2-|A|^2\phi^2)\,dV_g
       =\int_M w^2|\nabla(\phi/w)|^2\,dV_g\ge0 .
$$

</div>

[查看本章题解](SOLUTIONS.md#第七十二章)
