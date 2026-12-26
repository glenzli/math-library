# 第四十六章　GUE 的预解式：一个精确方程与一次虚部增益

第七章在固定的平滑宽度下删去一列，证明了半圆预解式方程逐渐成立。若条目正好来自高斯分布，可以换一条路：对独立坐标做一次分部积分，得到一个有限维的精确方程。这个方程里出现的是随机迹的平方的期望，并非期望的平方；要从精确方程读出确定性曲线，还必须足够精确地控制两者的差。

## 46.1　独立高斯坐标和预解式微分

取第十章归一化的高斯酉系综 $H\in\operatorname{Herm}_n$，$n\ge1$。在 Hermitian 矩阵上以 $\operatorname{Tr}(AB)$ 为实内积，取正交归一基 $(Q_a)_{a=1}^{n^2}$。由密度正比 $e^{-n\operatorname{Tr} H^2/2}$，可以写成 $H=n^{-1/2}\sum_a g_a Q_a$，其中 $g_a$ 相互独立且服从标准实正态。对上半平面 $z=E+i\eta$（$E\in\mathbb R,\eta>0$），沿用第七章「$zI$ 减矩阵」的符号：
$$
R(z)=(zI_n-H)^{-1},\qquad
G_n(z)=\frac1n\operatorname{Tr}R(z),\qquad M_n(z)=\mathbb E G_n(z).
$$
谱分解给 $\|R(z)\|\le1/\eta$ 和 $\operatorname{Im}G_n(z)<0$。对 $g_a$ 求导时，微分 $(zI_n-H)R=I_n$ 得
$$
\partial_{g_a}R=\frac1{\sqrt n}RQ_aR,
\qquad
\partial_{g_a}G_n=\frac1{n\sqrt n}\operatorname{Tr}(Q_a R^2).
\tag{46.1}
$$
这里是正号：原来的矩阵方程中 $H$ 前带负号。

**引理 46.1（正交基的两种迹收缩）。** 对任意复 $n\times n$ 矩阵 $B$，
$$
\sum_a Q_a B Q_a=(\operatorname{Tr}B)I_n,
\qquad
\sum_a\bigl|\operatorname{Tr}(Q_a B)\bigr|^2=\|B\|_F^2,
\tag{46.2}
$$
其中 $\|B\|_F^2=\operatorname{Tr}(B^*B)$。

**证明。** $\{Q_a\}$ 也是全体复矩阵空间在复 Hilbert–Schmidt 内积 $\langle A,B\rangle=\operatorname{Tr}(A^*B)$ 下的正交归一基，因为任何复矩阵是两个 Hermitian 矩阵的复线性组合。第二式就是 Parseval。将基的完备关系写成矩阵元，并由 $Q_a=Q_a^*$ 得
$$
\sum_a(Q_a)_{ij}(Q_a)_{kl}=\delta_{il}\delta_{jk}.
$$
乘以 $B_{jk}$ 并对 $j,k$ 求和，给出第一式。证毕。

## 46.2　精确方程里是哪一种平方

**定理 46.2（GUE 的有限维回路方程）。** 对每个 $n\ge1$ 和 $\eta>0$，
$$
1-z M_n(z)+\mathbb E[G_n(z)^2]=0.
\tag{46.3}
$$
若定义 $\varepsilon_n(z)=\mathbb E[(G_n(z)-M_n(z))^2]$，则
$$
1-zM_n+M_n^2=-\varepsilon_n,
\qquad |\varepsilon_n|\le \mathbb E|G_n-M_n|^2.
\tag{46.4}
$$

**证明。** 由 $(zI_n-H)R=I_n$ 取迹，有 $zG_n=1+n^{-1}\operatorname{Tr}(HR)$。对后项的每个独立高斯坐标用 $\mathbb E[g_a F]=\mathbb E[\partial_{g_a}F]$（复函数按实部、虚部使用），再用 (46.1) 与引理 46.1，
$$
\begin{aligned}
\mathbb E\frac1n\operatorname{Tr}(HR)
&=\frac1{n^{3/2}}\sum_a\mathbb E\bigl[g_a\operatorname{Tr}(Q_aR)\bigr]\\
&=\frac1{n^2}\sum_a\mathbb E\operatorname{Tr}(Q_a R Q_a R)
=\frac1{n^2}\mathbb E[(\operatorname{Tr}R)^2].
\end{aligned}
$$
由于固定 $\eta>0$ 时 $R$ 及其每个一阶导数有一致上界，分部积分合法。由 $\mathbb E G_n=M_n$ 展开中心化平方得到 (46.4)，并用三角不等式取模。证毕。

在 (46.3) 中没有共轭。如果直接把误差写成复变量的绝对平方方差，可能得到错误的符号和相位。绝对平方方差只为这里所需的模长提供上界。

## 46.3　用虚部而不是最大特征值方向来计方差

**引理 46.3（Ward 恒等式和四次分母界）。** 对任意 Hermitian $H$，
$$
R^*R=-\frac{\operatorname{Im}R}{\eta},\qquad
\|R^2\|_F^2\le\frac{-n\operatorname{Im}G_n}{\eta^3},
\tag{46.5}
$$
其中 $\operatorname{Im}R=(R-R^*)/(2i)$ 是 Hermitian 矩阵。

**证明。** 在 $H$ 的正交特征基里，$R$ 的本征值是 $r_i=(z-\lambda_i)^{-1}$，且 $-\operatorname{Im}r_i=\eta|r_i|^2$。逐项给出第一式。又 $|r_i|^2\le\eta^{-2}$，故 $\sum_i|r_i|^4\le\eta^{-2}\sum_i|r_i|^2= -n\operatorname{Im}G_n/\eta^3$。证毕。

**定理 46.4（GUE 预解式迹的方差界）。** 在定理 46.2 的条件下，
$$
\mathbb E|G_n-M_n|^2
\le\frac{-\operatorname{Im}M_n}{n^2\eta^3}
\le\frac1{n^2\eta^4}.
\tag{46.6}
$$

**证明。** 应用《高维概率》第七章命题 7.4 的高斯 Poincaré 不等式，分别控制 $\operatorname{Re}G_n$ 和 $\operatorname{Im}G_n$ 的实方差，再相加。由于固定 $\eta$ 时预解式的一、二阶坐标导数都是有限个 $R$ 与固定 $Q_a$ 的乘积，$G_n$ 与这些导数有界，满足该不等式的正则性条件。由 (46.1) 和 Parseval，
$$
\mathbb E|G_n-M_n|^2
\le\mathbb E\sum_a|\partial_{g_a}G_n|^2
=\frac1{n^3}\mathbb E\|R^2\|_F^2.
$$
代入 (46.5)，再用 $-\operatorname{Im}M_n\le\mathbb E|G_n|\le\eta^{-1}$，得结论。证毕。

最后一个纯范数界把每一条谱线都当成与 $E$ 相距不到 $\eta$。前一个界保留 $-\operatorname{Im}M_n$，即实际平滑谱密度的期望乘上 $\pi$。下一章将利用回路方程的两个根位于不同半平面，让这个虚部与选根时的距离因子抵消。

## 习题

[查看本章题解](SOLUTIONS.md#第四十六章)

<div data-mb-exercise="ch46-ex01">

**练习 46.1（坐标如何变回矩阵元）。** 记 $E_{ij}$ 为矩阵单位。用 $E_{jj}$ 以及对 $j<k$ 的 $(E_{jk}+E_{kj})/\sqrt2$、$\mathrm i(E_{jk}-E_{kj})/\sqrt2$ 组成基，算出 $H_{ii}$、$\operatorname{Re}H_{ij}$、$\operatorname{Im}H_{ij}$ 的方差，并给出 $\mathbb E H_{ij}H_{kl}$ 的统一表达式。

</div>

<div data-mb-exercise="ch46-ex02">

**练习 46.2（标量的回路方程）。** 当 $n=1$ 时，$H=g$ 为标准正态。直接用标量分部积分验证 (46.3)，不调用矩阵的完备关系。解释为何此时 (46.3) 也不是关于 $M_1$ 的无误差二次方程。

</div>

<div data-mb-exercise="ch46-ex03">

**练习 46.3（虚部给出局部质量上界）。** 对任意确定的 Hermitian $H$，证明
$$
\mu_H([E-\eta,E+\eta])\le -2\eta\operatorname{Im}G_n(E+i\eta),
$$
其中 $\mu_H$ 为经验谱测度。每个在区间中的特征值对该界贡献多少？

</div>

<div data-mb-exercise="ch46-ex04">

**练习 46.4（复平方和方差不是同一量）。** 令中心复变量 $X$ 在 $\{1,-1,i,-i\}$ 上等概率取值，算出 $\mathbb EX^2$ 与 $\mathbb E|X|^2$。然后给出使 $|\mathbb EX^2|=\mathbb E|X|^2$ 成立的一个非零随机例子。

</div>

<div data-mb-exercise="ch46-ex05">

**练习 46.5（比较两种平方误差界）。** 设在待考察的一列点上 $-\operatorname{Im}M_n(E_n+i\eta_n)\le C$，且 $\eta_n=n^{-1/2}$。比较 (46.6) 中两个上界，说明为什么只用 $\|R\|\le1/\eta_n$ 不能证明此处关于期望的均方收敛。

</div>
