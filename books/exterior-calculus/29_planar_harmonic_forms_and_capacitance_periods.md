# 第二十九章　给每个孔通一个电位，能否读出所有调和环流

在圆环上，沿圈流动的场可以没有散度，也没有旋度，同时还真的绕着孔走；把它转九十度，就得到从一圈流向另一圈的径向场。若形状不再是圆的，而是任意几处挖了孔，只凭猜一个角坐标就不够了。本章让每个孔的边界轮流取单位电位，证明所得的调和梯度已经张成全部相对调和一形式。转过九十度后，所有能保留下来的绝对调和环流就由同一个正定矩阵编码。

## 29.1　边界电位生成相对调和形式

设 $\Omega$ 是平面有界连通域，边界由光滑互不相交的简单闭曲线组成，外边为 $\Gamma_0$，内孔边分别为 $\Gamma_1,\ldots,\Gamma_r$。每圈按 $\Omega$ 的边界定向，故内圈为顺时针。对每个 $1\le i\le r$，令 $u_i$ 解标量 Laplace Dirichlet 问题
$$
\Delta_{\mathrm E} u_i=0\ \text{于 }\Omega,\qquad
u_i|_{\Gamma_j}=\delta_{ij}\quad(0\le j\le r).
\tag{29.1}
$$
这里 $\Delta_{\mathrm E}$ 表示标量的标准欧氏 Laplace 算子 $\partial_x^2+\partial_y^2$，即 $-\Delta_H$ 在函数上的式子。使用光滑边界的标量 Dirichlet 存在和正则性；也可先用满足迹的测试函数和 Dirichlet 能量的极小化构造弱解，再用标量椭圆正则性。本章不使用一般有边界 Hodge 分解来证明这一点。

由 $d^2=0$ 与 $\delta d u_i=-\Delta_{\mathrm E}u_i=0$，$du_i$ 是闭且余闭的。每个边界圈上 $u_i$ 为常数，所以切迹 $(du_i)_T=0$；它们均为相对调和。上一章的星把 $du_i$ 送成绝对调和形式 $\star du_i$，其向量代理是把 $\nabla u_i$ 逆时针转九十度，因而在孔边界上沿切向流动。

**定理 29.1（平面域的两组调和基底）。** $\{du_1,\ldots,du_r\}$ 是相对调和一形式的一组基，$\{\star du_1,\ldots,\star du_r\}$ 是绝对调和一形式的一组基。

**证明。** 相对调和一形式 $\alpha$ 满足 $d\alpha=0$，且每圈上切迹为零。它对 $\Omega$ 内每条闭路的积分也为零：先对一条简单闭曲线应用 Green–Stokes 公式，取其内部并挖去其中包含的孔，闭曲线积分只由这些孔的边界周期给出。任意闭路可在内部逼近成一般位置的有限折线，解开有限自交点后按方向分割成若干简单闭曲线；由闭性、局部原函数和积分的连续性得到同一结论。因此存在单值势 $u$ 使 $\alpha=du$，在边界附近用半圆盘上的局部原函数也可将其光滑地接到边界。$\delta\alpha=0$ 说明 $u$ 调和，切迹为零说明 $u$ 在各边界分量是常数。令外圈常数为零（减去全局常数），记余下常数为 $c_i$；由标量 Dirichlet 唯一性，$u=\sum_i c_i u_i$。若 $\sum_i c_i du_i=0$，则该势是常数，因外圈零必处处为零，内圈读数又给每个 $c_i=0$。最后用星的双向等价得到绝对调和基底。证毕。

这个论证也说明相对调和的 $du_i$ 在普通的上同调中都是恰当的，但若要求势在**所有**边界上为零，它们一般不再是相对恰当。孔的拓扑信息可以藏在边界常数差里，不一定要让相对形式产生非零的闭路积分。

## 29.2　循环周期与能量是同一份容量矩阵

定义实矩阵
$$
C_{ji}=\int_{\Gamma_j}\star du_i
      =\int_{\Gamma_j}\partial_\nu u_i\,dS,\qquad 1\le i,j\le r.
\tag{29.2}
$$
边界定向是 $\tau=J\nu$，而平面一形式的星将向量逆时针旋转，即 $\star du_i(\tau)=\partial_\nu u_i$，故 (29.2) 的符号适用于内圈顺时针而不需另加负号。

**命题 29.2（容量矩阵的互易与正定性）。** 有
$$
C_{ji}=\int_\Omega \nabla u_i\cdot\nabla u_j\,dA ,
\qquad
c^{\mathsf T}C c=\int_\Omega\left|\nabla\sum_i c_i u_i\right|^2\,dA .
\tag{29.3}
$$
因此 $C$ 对称正定（$r=0$ 时不出现此矩阵）。$C_{ji}\le0$ 对 $i\ne j$，对角元为正。

**证明。** 用标量 Green 公式将内积变成 $\int_{\partial\Omega}u_j\partial_\nu u_i$，调和性令体项消失；$u_j$ 只在第 $j$ 孔等于一，便得 (29.3)。若二次型为零，线性组合的势是常数，由外圈零知常数为零，继而各内圈的 $c_i$ 都为零。非对角元的符号由最大值原理给：$u_i\ge0$ 且在 $\Gamma_j$ 上为零，故从边界向内的导数非负，外法向导数非正；正定性则立即给每个对角元正。证毕。

边界电位 $c$ 生成绝对调和式 $\alpha_{\rm har}=\sum_i c_i\star du_i$，其孔周向量为 $p=Cc$，所以任何指定的周期都恰有一个绝对调和代表，且能量为 $p^{\mathsf T}C^{-1}p$。更具体地，若 $\alpha$ 是同周期的任一光滑闭一形式，$\alpha-\alpha_{\rm har}$ 因周期全零可写成 $df$。按 (28.1) 与绝对法迹为零，
$$
\|\alpha\|_2^2=\|\alpha_{\rm har}\|_2^2+\|df\|_2^2 .
\tag{29.4}
$$
这说明在给定周期的闭一形式中，绝对调和代表不仅唯一，而且能量最小。

## 29.3　圆环上的符号与归一化

圆环 $a<\rho<b$ 只有一个孔，单位孔电位为 $u_1(\rho)=\log(b/\rho)/\log(b/a)$。于是
$$
du_1=-\frac{d\rho}{\rho\log(b/a)},\qquad
\star du_1=-\frac{d\theta}{\log(b/a)},\qquad
C_{11}=\frac{2\pi}{\log(b/a)}.
$$
内圈顺时针，$\int_{\Gamma_1}d\theta=-2\pi$，所以周期的正号来自两个负号。若要求绝对调和式的内圈周期为一，它就是 $-d\theta/(2\pi)$，能量是 $\log(b/a)/(2\pi)$，既可由 $C^{-1}$ 读出，也可直接积。若误用盘边界的逆时针方向来绕内孔，电位与周期的矩阵符号就会被翻过来。

## 习题

<div data-mb-exercise="ch29-ex01" data-mb-answer="ch29-ex01-answer">

**练习 29.1。** 在圆环直接算 $du_1$ 的能量及 $\star du_1$ 在内圈与外圈的两个周期，核对正定性和总边界周期为何为零。

</div>

<div data-mb-exercise="ch29-ex02" data-mb-answer="ch29-ex02-answer">

**练习 29.2。** 在有两个孔的域中，设某模型的容量矩阵为 $\begin{pmatrix}4&-1\\-1&3\end{pmatrix}$。给定周期 $p=(1,2)^{\mathsf T}$，求边界电位与绝对调和代表的能量。

</div>

<div data-mb-exercise="ch29-ex03" data-mb-answer="ch29-ex03-answer">

**练习 29.3。** 将外圈也作为可变电位，置 $u_0=1-\sum_{i=1}^r u_i$。证明全容量矩阵的各行和都为零，核恰为常量电位向量，并说明只固定外圈电位后为什么不能再留下这个零模。

</div>

<div data-mb-exercise="ch29-ex04" data-mb-answer="ch29-ex04-answer">

**练习 29.4。** 在圆环取闭一形式 $\alpha=-d\theta/(2\pi)+d(x_1)$。求其内圈周期及能量，并指出能量哪一部分可由固定周期去掉。

</div>

<div data-mb-exercise="ch29-ex05" data-mb-answer="ch29-ex05-answer">

**练习 29.5。** 把平面域 $\Omega$ 均匀放大 $\lambda>0$。用调和函数的尺度变换证明对应的容量矩阵无量纲、不变，并用边界通量或 Dirichlet 能量中的另一个观察方式核对。

</div>
