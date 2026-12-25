# 第五十四章　周期矩阵为什么不仅给出一个复环面，还能给出一只具有正曲率的 Theta 线丛

第九章用归一化全纯微分得到具有正定虚部的周期矩阵，第二十、二十一章把除子积分放进 Jacobi 环面。为了从这个环面进一步研究全纯线丛和除子，一个关键工具是 Riemann Theta 级数。它不是环面上的单值全纯函数，而是满足精确准周期关系的全纯截面。这些变换因子还直接给出线丛的一阶 Chern 类及其主极化。

## 54.1 全纯多变量高斯级数

设 $g\ge1$，$\Omega$ 为复对称 $g\times g$ 矩阵，$Y=\operatorname{Im}\Omega$ 实对称正定。取复向量 $z\in\mathbb C^g$。定义

$$
 \theta(z\mid\Omega)=
 \sum_{n\in\mathbb Z^g}
       \exp(\pi i n^T\Omega n+2\pi i n^Tz).
 \tag{54.1}
$$

在任何紧致 $z$ 集合上，取 $c>0$ 使 $n^TYn\ge c|n|^2$，并取 $A$ 使 $|\operatorname{Im}z|\le A$，项的模长满足

$$
 \left|e^{\pi i n^T\Omega n+2\pi i n^Tz}\right|
    \le e^{-\pi c|n|^2+2\pi A|n|}.
$$

所以级数在紧集正常收敛；对 $z$ 作任何有限阶偏导只出现多项式增长的 $n$ 因子，仍正常收敛。这证明 $\theta$ 全纯，允许逐项微分。若 $\Omega$ 也在虚部正定的对称矩阵域中变化，局部紧集上同样有统一的 $c>0$，从而对对称矩阵独立变量亦可逐项微分。例如当 $j<k$ 时，$\Omega_{jk}$ 表示同时变化 $(j,k),(k,j)$ 两条目，故

$$
 \partial_{z_j}^2\theta=4\pi i\,\partial_{\Omega_{jj}}\theta,\qquad
 \partial_{z_j}\partial_{z_k}\theta
             =2\pi i\,\partial_{\Omega_{jk}}\theta.
 \tag{54.2}
$$

这些 heat equation 型恒等式只来自指数中的二次型，尤其要区分对角矩阵坐标与独立非对角坐标的系数。

## 54.2 准周期性及复环面上的截面

对任意 $m,l\in\mathbb Z^g$，直接使用整数 Fourier 指数及 $n\mapsto n+l$ 重排，得到

$$
 \boxed{\theta(z+m)=\theta(z),\qquad
 \theta(z+\Omega l)
   =e^{-\pi i l^T\Omega l-2\pi i l^Tz}\theta(z).}
 \tag{54.3}
$$

第二式不是普通周期。记环面 $A_\Omega=\mathbb C^g/(\mathbb Z^g+\Omega\mathbb Z^g)$。对格点 $\gamma=m+\Omega l$ 定义因子

$$
 j_\gamma(z)=e^{-\pi i l^T\Omega l-2\pi i l^Tz}.
$$

验证结合关系：对 $\eta=m'+\Omega l'$，$j_\eta(z+\gamma)j_\gamma(z)$ 的指数中有交叉项 $-2\pi i\,l'^T\Omega l$，并多出 $-2\pi i\,l'^Tm$（其指数为一）。利用 $\Omega$ 对称性整理得 $j_{\gamma+\eta}(z)$。因此如下格作用是自洽的：

$$
 (z,w)\longmapsto(z+\gamma,j_\gamma(z)w).
$$

它给出环面上的全纯线丛 $L$，而截面对应全纯函数 $f$ 满足 $f(z+\gamma)=j_\gamma(z)f(z)$。特别地 Theta 是一个非零全纯截面：在其实周期 Fourier 展开中零频系数一，绝不恒零。由于它的准周期因子从不消失，其零点集合则在格平移下不变，下降为环面上的一个有效零除子。

## 54.3 正定周期矩阵给出的 Hermitian 度量

写 $y=\operatorname{Im}z$。定义纤维范数

$$
 \|(z,w)\|^2=\exp(-2\pi y^TY^{-1}y)|w|^2.
 \tag{54.4}
$$

平移 $z\mapsto z+m+\Omega l$ 时，$y\mapsto y+Yl$，而

$$
 |j_\gamma(z)|^2=e^{2\pi l^TYl+4\pi l^Ty}.
$$

同时 (54.4) 的指数变化为 $-4\pi l^Ty-2\pi l^TYl$，恰好抵消，所以这是线丛 $L$ 上良定义的光滑 Hermitian 度量。

用线丛 Chern 曲率的标准公式：在全纯局部标架下，若纤维范数平方权重为 $h(z)$，则代表一阶 Chern 类的实 $(1,1)$ 形式为 $-(i/2\pi)\partial\bar\partial\log h$。这里 $h=e^{-2\pi y^TY^{-1}y}$；于是

$$
 \begin{aligned}
 \partial\bar\partial(y^TY^{-1}y)
    &=\tfrac12\sum_{j,k}(Y^{-1})_{jk}\,dz_j\wedge d\bar z_k,\\
 \boxed{\omega_L=c_1(L,h)
   =\frac i2\sum_{j,k}(Y^{-1})_{jk}\,dz_j\wedge d\bar z_k.}
 \end{aligned}
 \tag{54.5}
$$

因为 $Y^{-1}$ 正定，这个形式是正的，因此该全纯线丛具有正曲率。在此我们使用标准的 Hermitian 线丛 Chern–Weil 公式；这里只计算代表类的显式形式，不需要预先应用复环面嵌入定理。

## 54.4 为什么这是主极化

用格坐标 $z=u+\Omega v$，其中实向量 $u,v$ 按整数格取模。将 $dz=du+\Omega dv$、$d\bar z=du+\bar\Omega dv$ 代入 (54.5)。由于 $Y^{-1}$ 对称，$du\wedge du$ 项为零；由于 $\Omega=X+iY$ 对称，矩阵 $\Omega^TY^{-1}\bar\Omega=XY^{-1}X+Y$ 也是实对称，故 $dv\wedge dv$ 项为零。混合项系数为 $(i/2)Y^{-1}(\bar\Omega-\Omega)=I$，所以

$$
 \boxed{\omega_L=\sum_{j=1}^g du_j\wedge dv_j.}
 \tag{54.6}
$$

对整数格的交替型取基 $(e_1,\ldots,e_g,\Omega e_1,\ldots,\Omega e_g)$，矩阵为

$$
 \begin{pmatrix}0&I_g\\-I_g&0\end{pmatrix}.
 \tag{54.7}
$$

其行列式为一，故整数型是幺模的。这个正整数交替型称主极化；和只能定义实的正 Hermitian 二次型相比，它还保留完整的整数周期数据。并且

$$
 \int_{A_\Omega}\frac{\omega_L^g}{g!}=1
 \tag{54.8}
$$

因为展开后各 $du_j\wedge dv_j$ 仅能出现一次，积分在格坐标单位立方体上为一（按复定向）。这和线丛的最高 Chern 交数为 $g!$ 相符。

## 54.5 一维 Theta 的零点和环面次数

取 $g=1$，写 $\Omega=\tau$，$\operatorname{Im}\tau>0$。计算

$$
 \theta\left(\frac{1+\tau}{2}\,\middle|\,\tau\right)
  =\sum_{n\in\mathbb Z}(-1)^n e^{\pi i\tau(n^2+n)}=0.
 \tag{54.9}
$$

因为 $n$ 与 $-n-1$ 的二次指数相等而符号相反，绝对收敛保证可以这样配对。这一点已经给出一个零点。下面证明每个基本平行四边形内恰有一个零点（计重数）。

由准周期性，Theta 的对数导数 $q(z)=\theta'(z)/\theta(z)$ 在无零处满足 $q(z+1)=q(z)$，$q(z+\tau)=q(z)-2\pi i$。选一个边界不经过零点的基本平行四边形 $P$（零点离散，所以可选这样的平移）。沿其正向边界积分，上下两条对边相减产生 $2\pi i$，左右两条因 $1$-周期相消，故

$$
 \frac1{2\pi i}\oint_{\partial P}q(z)\,dz=1.
$$

由辐角原理，每个格平移意义下的基本域恰有一个零点且为单根。结合 (54.9)，它就是 $\tfrac12(1+\tau)$ 模周期格的像。这个一维结论和 (54.8) 的线丛次数一一致。高维 Theta 零除子如何对应曲面上的特殊除子，需要 Riemann 消失定理等更深的结果；上述计算本身并未证明那种对应。

## 习题

<div data-mb-exercise="ch54-ex01">

**练习 54.1。** 用重标格点的方式从 (54.1) 导出两个准周期式 (54.3)，并计算格点 $m+\Omega l$ 的变换因子。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2。** 对 $g=2$，直接逐项微分证明 $\partial_{z_1}\partial_{z_2}\theta=2\pi i\partial_{\Omega_{12}}\theta$，解释因子为何不是 $4\pi i$。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3。** 若 $g=1,\Omega=ib$，$b>0$，将 Chern 形式写成通常实部、虚部坐标的形式，并计算其在基本矩形上的积分。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4。** 对 $g=1$，证明 $\theta((1+\tau)/2)=0$，再通过无零边界的平行四边形上的对数导数积分说明它的零阶恰为一。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5。** 对 $g=2$，用 (54.6) 直接计算 $\omega_L^2$ 的积分，并验证格上的交替型矩阵行列式。

</div>

[查看本章题解](SOLUTIONS.md#第五十四章)
