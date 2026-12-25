# 第三十四章　把圆形模糊核拉成椭圆，边界会按什么曲率移动

同样一段弯曲边界，用圆形热核模糊后取半阈值，收缩快慢只看曲率。若核朝某个方向扩得更宽，轮廓的朝向也会影响收缩。尤其是核的扩散轴与轮廓斜交时，不能只把沿切线的方差拿来替换原来的热时间：真正负责改变阈值的，是落在界面薄层内的位移，它已被「法向接近零」这一条件筛了一遍。这一章先算出筛选后的协方差，再把公式写成一种不依赖坐标的各向异性曲率。

## 34.1　法向薄层读到的是切向条件协方差

令 $E\subset\mathbb R^d$ 为有界区域，边界是紧的 $C^3$ 嵌入超曲面，$d\ge2$。设 $\Sigma$ 为常系数对称正定矩阵，取 $\partial_t u=\operatorname{div}(\Sigma\nabla u)$ 的核
$$
 G_{\Sigma,t}(x)=\frac{e^{-x^\top\Sigma^{-1}x/(4t)}}{(4\pi t)^{d/2}\sqrt{\det\Sigma}},
 \qquad
 u_t=G_{\Sigma,t}*\mathbf1_E.
$$
它是协方差 $2t\Sigma$ 的正态密度。边界一点 $p$ 的外单位法向为 $n$，外向形算子记为 $B$，球的 $B$ 特征值取正。在切向与法向的正交分解中写
$$
 \Sigma=\begin{pmatrix}A&b\\b^\top&a\end{pmatrix},\quad
 a=n^\top\Sigma n,\quad C_n=A-\frac{bb^\top}{a},\quad
 \gamma(n)=\sqrt a .
 \tag{34.1}
$$
对协方差 $2\Sigma$ 的正态变量 $Z=(Z_T,Z_n)$，在 $Z_n=0$ 下的切向协方差为 $2C_n$；它不同于无条件的 $2A$。

**定理 34.1（各向异性半阈值及邻近阈值）。** 固定有界参数 $\ell$，令 $E_{t,\ell}=\{u_t>1/2+\ell\sqrt t\}$。对充分小 $t$，新边界是原边界的法向图，且其有符号向外位移一致为
$$
 s_t(p;\ell)=-t\Big[\operatorname{tr}(C_n B)+2\sqrt\pi\,\ell\,\gamma(n)\Big]
                 +O(t^{3/2}).
 \tag{34.2}
$$

**证明。** 在 $p$ 为原点的正交坐标中写 $E$ 局部为 $y_n<h(y_T)$，其中 $h(z)=-\frac12 z^\top Bz+O(|z|^3)$。对 $h$ 用光滑截断作全局延拓，保持 $|h(z)|\le C|z|^2$；几何与延拓图域在一个固定邻域内相同，替换对 $(s n)$ 处的卷积只带来指数小的误差。令 $g(z,r)=G_{\Sigma,1}(z,r)$ 为在此坐标下的密度。扣除恰为半数的半空间积分后，
$$
 u_t(p+s n)-\tfrac12
   =\int_{\mathbb R^{d-1}}\int_0^{\eta_t(z)}g(z,r)\,dr\,dz+O(e^{-c/t}),
 \qquad \eta_t(z)=\frac{h(\sqrt t\,z)-s}{\sqrt t}.
$$
当 $|s|\le M t$ 时，以 $g(z,0)\eta_t(z)$ 代内积分的误差为 $O(t)$：对 $r$ 求导的 Gaussian 密度一致受 $C e^{-c|z|^2}$ 控制，且 $|\eta_t|\le C\sqrt t(1+|z|^2)$。向上限放进 $h$ 的二次项，三次余项与 Gaussian 矩再给 $O(t)$。利用
$$
 \int g(z,0)\,dz=\frac1{2\sqrt\pi\,\gamma(n)},\qquad
 \frac{\int zz^\top g(z,0)\,dz}{\int g(z,0)\,dz}=2C_n,
$$
即得到一致展开
$$
 u_t(p+s n)=\tfrac12-\frac{s+t\operatorname{tr}(C_n B)}
                                {2\sqrt{\pi t}\,\gamma(n)}+O(t).
 \tag{34.3}
$$
第一等式来自 $Z_n$ 的方差 $2a$；第二等式可将 $Z_T-(b/a)Z_n$ 与 $Z_n$ 作协方差为零的正态分解。

为认证边界是一张图，取常数 $L$ 大，使距离原边界超过 $L\sqrt t$ 的点，由正态尾概率保持在原先的一侧。对每一条法线在 $|s|\le L\sqrt t$ 内求导，图域主项为 $-t^{-1/2}\int g(z,\eta_t(z))\,dz$；限制到 $|z|\le1$ 可得它负且绝对值至少 $c/\sqrt t$。替换图域的导数误差是指数小量乘 $t^{-1/2}$，故仍严格下降。另一方面，由 (34.3) 对 $\pm M t$ 取足够大的固定 $M$，阈值在两者间恰被穿过一次。紧边界给统一图尺寸、曲率和管状邻域，所有常数可一致取值。把该根代进 (34.3)，即得 (34.2)。$\square$

在平面上只有一个切向方向，此时 $C_n=\det\Sigma/(n^\top\Sigma n)$。例如 $\Sigma=\operatorname{diag}(4,1)$，斜法向 $n=(1,1)/\sqrt2$ 给 $C_n=8/5$，而只对切向取未条件化方差相当于用 $A=5/2$；两种公式即使在一段圆弧上也给不同的速度。

## 34.2　为什么另一个角度看是各向异性曲率

把 $\gamma$ 延拓为一齐次函数 $\gamma(v)=\sqrt{v^\top\Sigma v}$，$v\ne0$。定义各向异性平均曲率
$$
 H_\gamma=\operatorname{div}_{\partial E}(\nabla\gamma(n))
            =\operatorname{tr}_{T}\big(D^2\gamma(n) B\big).
$$
第二式是沿切平面对 $\nabla\gamma(n)$ 用链式法则，其中 $dn$ 在切空间正是 $B$。直接求二阶导得
$$
 D^2\gamma(n)=\frac{\Sigma}{\gamma(n)}
               -\frac{\Sigma n\,(\Sigma n)^\top}{\gamma(n)^3}.
$$
限制到切空间就是 $C_n/\gamma(n)$。因此半阈值步的速度为 $-\gamma(n) H_\gamma$，曲率和迁移率不是同一个量。具体的单步展开并不自行证明迭代通过界面奇点后仍收敛；一般各向异性阈值方案的收敛框架见 [Ishii、Pires 与 Souganidis](https://doi.org/10.2969/jmsj/05120267)。

另一个核对方法是令 $L=\Sigma^{1/2}$，取 $x=Ly$。变换的 Jacobian 与核归一常数抵消，所以各向异性模糊、阈值恰好是 $L$ 坐标中的普通热核模糊、阈值。特别地，$E=L B_R$（原点的半径 $R$ 球的线性像）在一个小的半阈值步后仍是同形椭球；其中球坐标半径变成 $R-(d-1)t/R+O(t^{3/2})$。这也可由 $E$ 上的 $\nabla\gamma(n)=p/R$ 得 $H_\gamma=(d-1)/R$，对应的向外速度为 $-(d-1)\gamma(n)/R$。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　平壁可以分清法向尺度与曲率。** 对半空间和任意正定 $\Sigma$，求 $u_t$ 的精确法向函数，再给阈值 $1/2+\ell\sqrt t$ 的一阶位移。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　斜着放的扩散椭圆。** 对平面 $\Sigma=\operatorname{diag}(4,1)$，计算法向依次为 $(1,0),(0,1),(1,1)/\sqrt2$ 的 $C_n$。若三处曲率都为 $\kappa>0$，比较它们的半阈值速度。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　直接从切片计算条件协方差。** 对 (34.1) 的分块正态变量，说明 $Z_T-bZ_n/a$ 与 $Z_n$ 独立；再用矩阵二次型证明 $C_n$ 正定。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　椭球同形收缩为何不是等法向位移。** 对 $E=L B_R$ 求边界点的外法向和 $\gamma(n)$，比较 $\partial_R p\cdot n$，核对半径的一阶变化给出 (34.2) 的结果。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　扩散轴和曲率轴不必重合。** 在三维一点的切向基中给定 $A=\begin{pmatrix}5&1\\1&3\end{pmatrix}$、$b=(1,2)^\top$、$a=5$、$B=\begin{pmatrix}2&1\\1&1\end{pmatrix}$。计算半阈值速度；若误用 $A$，差多少？

</div>

[查看习题解答](SOLUTIONS.md#第三十四章)
