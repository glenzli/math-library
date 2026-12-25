# 第七十二章　第二基本形式的长度为何比它自身变化得更慢

普通 Cauchy–Schwarz 只能说张量范数的变化不超过张量分量的变化。但对极小超曲面，第二基本形式及其协变导数的分量不是独立的：一方面其迹为零，另一方面 Codazzi 使导数的三个指标全对称。这两条约束会给出比一般张量更强的梯度不等式。在曲面维数为二时，这甚至能变成一条等式，并把另一个看似弯曲的度量变为局部平坦。

## 72.1 从迹零及三指标对称数出锐系数

沿用第七十章的常曲率环境 $\kappa$、维数 $m\ge2$、双侧极小超曲面及形算子 $A$。写 $a=|A|=\sqrt S$。先在 $a>0$ 的一点计算，选该点的正交规范主标架，满足 $A_{ij}=\lambda_i\delta_{ij}$。记 $T_{ijk}=\nabla_k A_{ij}$。Codazzi 与 $A$ 的对称性给 $T$ 的三个指标全对称，迹零条件求导给 $\sum_i T_{iik}=0$。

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
在 $|\nabla A|^2=\sum_{i,j,k}T_{ijk}^2$ 中，属于三指标至少有两个相同的项，可按重复的指标 $i$、剩下的指标 $k$ 分组。当 $i\ne k$，同一个 $T_{iik}^2$ 出现三遍；而三指标相同的 $T_{kkk}^2$ 只出现一遍。全不同指标的项非负，可以舍去。遂得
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
这就是此处的精细 Kato 不等式，系数 $1+2/m$ 来自重复指标不能孤立出现；它不是额外的几何正性假设。习题中的迹零对称张量例子还会检验此系数在所用点态代数假设下不可再提高。

## 72.2 消化 Simons 方程中的梯度项

在 $a>0$ 的开集上，$\tfrac12\Delta a^2=a\Delta a+|\nabla a|^2$。由 (70.3) 与 (72.1)，
$$
 \boxed{a\Delta a\ge \frac2m|\nabla a|^2+(m\kappa-a^2)a^2.}
 \tag{72.2}
$$
为了在后续积分中不避开 $a=0$ 的点，令 $a_\epsilon=\sqrt{S+\epsilon^2}$，其中 $\epsilon>0$。在 $a>0$ 处，$\nabla a_\epsilon=(a/a_\epsilon)\nabla a$；在 $a=0$ 处，$\nabla S=2\langle\nabla A,A\rangle=0$，故 $\nabla a_\epsilon=0$。这样 (72.1) 的右侧可在全流形改成 $\nabla a_\epsilon$，而 $\tfrac12\Delta(a_\epsilon^2)=\tfrac12\Delta S$。故有全局光滑不等式
$$
 a_\epsilon\Delta a_\epsilon
   \ge\frac2m|\nabla a_\epsilon|^2+m\kappa S-S^2 .
 \tag{72.3}
$$
特别当 $\kappa=0$ 时，右侧还能估为 $\frac2m|\nabla a_\epsilon|^2-a_\epsilon^4$，这将使下一章能用带零点的曲率函数构造试探函数。正则化没有把零曲率的点排除出估计。

## 72.3 二维的等号与另一张平坦度量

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
所以这张由曲率范数重新定标得到的度量局部平坦。若环境为 Euclidean 空间，则 $K=-a^2/2<0$，(72.4) 也可写成 $\Delta\log(-K)=4K$。这是一条由极小性得到的 Ricci 型条件：它说明原度量与一张平坦度量之间具有精确的关系；若 $a=0$，$\widehat g$ 退化而不再是 Riemann 度量，不能强行延拓该结论。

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

**练习 72.5。** 在 Euclidean 空间的极小超曲面上，证明单位法向 $n$ 满足 $\Delta_g n=-|A|^2 n$。若存在一个常环境向量 $b$ 使 $w=\langle n,b\rangle>0$ 处处成立，再证明对任意紧支撑光滑实函数 $\phi$，
$$
 \int_M(|\nabla\phi|^2-|A|^2\phi^2)\,dV_g
       =\int_M w^2|\nabla(\phi/w)|^2\,dV_g\ge0 .
$$

</div>

[查看本章题解](SOLUTIONS.md#第七十二章)
