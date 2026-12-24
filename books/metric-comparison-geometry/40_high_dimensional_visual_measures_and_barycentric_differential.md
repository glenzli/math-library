# 第四十章　高维双曲空间的视觉测度怎样变化，边界重心映射的导数如何写成矩阵

在双曲圆盘中，视觉概率测度的密度就是 Poisson 核，给边界同胚取重心后，内部延拓即使面对不可微的边界函数仍然光滑。在更高维，视觉密度的指数不再是一；它恰好等于边界球面的维数。这一指数会出现在重心方程的导数里。我们把该导数写成两个方向协方差矩阵之间的关系，使得后续可以不用逐个求解重心的位置，就直接估计延拓映射的体积变化。

## 40.1 视觉密度来自边界共形伸缩率

令 $X=\mathbb H^n$ 为曲率恒为 $-1$ 的实双曲空间，$n\ge2$，用[第三十七章](37_hyperbolic_busemann_hessian_and_boundary_barycenter.md)的 Lorentz 双曲面模型：

$$
X=\{x=(x_0,\widehat x):\langle x,x\rangle_L=-1,\ x_0>0\},
\quad
\langle x,y\rangle_L=-x_0y_0+\widehat x\cdot\widehat y.
$$

基点 $o=(1,0)$；边界方向 $\xi\in S^{n-1}$ 由未来零向量 $\ell_\xi=(1,\xi)$ 的正射线表示，从 $o$ 看各向均匀的概率测度记作 $\sigma$。Busemann 函数归一化为

$$
b_\xi(x)=\log[-\langle x,\ell_\xi\rangle_L].
$$

对于任意点 $x$，取一个双曲等距映射 $g$ 将 $o$ 送到 $x$，令 $\mu_x=g_*\sigma$。任意两个此类 $g$ 相差一个固定 $o$ 的等距映射（在边界是正交变换），都保持 $\sigma$，所以定义不依赖选择。

现在计算 $g^{-1}$ 在边界的伸缩率。写

$$
g^{-1}\ell_\xi=t(\xi)\ell_{\eta(\xi)},\qquad
t(\xi)=-\langle x,\ell_\xi\rangle_L=\exp b_\xi(x)>0.
$$

其中 $\eta$ 是 $g^{-1}$ 诱导的球面映射。设 $a\in T_\xi S^{n-1}$，对上式沿 $a$ 微分得到

$$
g^{-1}(0,a)=(dt(a))\ell_\eta+t(0,d\eta(a)).
$$

右边第一项为零范数向量，与第二项 Lorentz 正交（由 $\eta\cdot d\eta(a)=0$），而 $g$ 保持 Lorentz 内积。故 $|a|^2=t^2|d\eta(a)|^2$。由极化，这是一倍数为 $t^{-1}$ 的球面共形微分；所以绝对 Jacobian 为 $t^{-(n-1)}$。通过测度换元，

$$
\boxed{d\mu_x(\xi)=e^{-(n-1)b_\xi(x)}\,d\sigma(\xi).}
\tag{40.1}
$$

密度积分为一是因为来自全局球面微分同胚的换元，而不必单独进行一个高维奇异积分。这也给出对任意双曲等距映射 $a$ 的相容性 $\mu_{a(x)}=a_*\mu_x$。

若用球模型坐标 $z\in\mathbb R^n,|z|<1$，则 $x=((1+|z|^2)/(1-|z|^2),2z/(1-|z|^2))$。密度变成

$$
\left(\frac{1-|z|^2}{|\xi-z|^2}\right)^{n-1}.
\tag{40.2}
$$

当 $n=2$，这正是[第三十九章](39_disk_visual_measures_and_conformal_barycentric_extension.md)的圆盘指数一公式；在高维不能沿用同一个指数。

## 40.2 从梯度读取视觉方向的精确协方差

令 $U_x(\xi)=\nabla_x b_\xi(x)$；这个单位向量与从 $x$ 朝向 $\xi$ 的单位切向量相反（沿该射线 Busemann 函数以速度 $-1$ 下降）。在中心处，当单位切向量 $a$ 与边界坐标统一识别时，$U_o(\xi)=-\xi$。Busemann 的跨基点相容性和 $\mu_x=g_*\sigma$ 说明，在 $x$ 的切空间中，$U_x(\xi)$ 按 $\mu_x$ 采样时仍匀布于单位球面。因此

$$
\int U_x\,d\mu_x=0,\qquad
\int U_x\otimes U_x\,d\mu_x=\frac1n I.
\tag{40.3}
$$

这里 $U\otimes U$ 是 $v\mapsto\langle U,v\rangle U$ 的实自伴算子。第一式由球面对称相消；第二式因协方差在所有正交变换下不变而为标量恒等，取迹为一即得 $1/n$。

另外从 (40.1) 对 $x$ 求导，对任意切向量 $v$，视觉密度的方向导数为

$$
\partial_v(d\mu_x)=-(n-1)\langle U_x,v\rangle\,d\mu_x.
\tag{40.4}
$$

此式是在固定的基点边界坐标中求导，积分的测试函数不随 $x$ 变化时可以直接使用它。对比 (40.3)，所有密度方向导数的总质量为零，和 $\mu_x$ 始终是概率测度一致。

## 40.3 高维边界重心延拓

令 $h:\partial X\to\partial Y$ 是两个曲率 $-1$ 的双曲 $n$ 维空间之间的边界球面同胚。定义

$$
F_h(x)=\operatorname{bar}(h_*\mu_x).
$$

因为视觉密度在整个球面严格正且无原子，同胚推前仍无原子、且每个非空开集有正质量。由[第三十八章](38_hyperbolic_boundary_measures_weak_continuity_and_critical_atoms.md)的边界重心定理，重心唯一存在于 $Y$ 内部。其定义等价于在 $y=F_h(x)$ 满足

$$
\int_{\partial X} V_y(\xi)\,d\mu_x(\xi)=0,\qquad
V_y(\xi)=\nabla_y b_{h(\xi)}(y).
\tag{40.5}
$$

对任意内部 $x,y$ 的紧参数集，密度和 Busemann 函数及其任意阶空间导数关于边界方向共同有界；可在积分下逐阶微分，完全不需要 $h$ 的导数。由 Busemann Hessian 公式 $\operatorname{Hess}b=I-db\otimes db$（度量与自伴算子对应），重心方程对 $y$ 的导数正定：对于非零向量 $a$，积分的 $\|a\|^2-\langle a,V_y\rangle^2$ 不可能恒零，因为方向分布对每个开集有正质量。隐函数定理于是给 $F_h$ 是光滑映射。

与二维情形一样，它满足前后复合的自然性 $F_{a\circ h\circ b}=a\circ F_h\circ b$，其中 $a,b$ 分别是目标与源上的双曲等距映射（边界上用它们的限制）。重心本身与等距映射相容，视觉测度也相容，两次换元即可。特别地，若 $h$ 由双曲等距映射诱导，则延拓恰等于该映射。

闭球紧化的边界连续性同样成立。由 (40.2)，$z_j\to\xi_0$ 时，在与 $\xi_0$ 相隔固定正距离的球面集合上密度一致趋零，故 $\mu_{z_j}$ 弱收敛到 $\xi_0$ 的点质量。推前重心不能有有限点的子列，否则 (40.5) 取极限将得到某一单位梯度为零。若有子列重心方向离 $h(\xi_0)$ 有固定正距离，则在 $h(\xi_0)$ 附近的小帽内，推前测度最终质量超过 $3/4$；利用[第三十八章](38_hyperbolic_boundary_measures_weak_continuity_and_critical_atoms.md)的远离帽 Busemann 下界，势值至少为半个重心距基点的距离加统一常数，趋于正无穷，与极小势不超过基点的零值矛盾。故重心渐近方向必为 $h(\xi_0)$。这证明了延拓的正确连续边界值，但尚未断言它是内部微分同胚。

## 40.4 目标 Hessian 与交叉协方差给出导数

固定 $x$，记 $y=F_h(x)$，并以各自切空间度量识别自伴算子。定义目标方向协方差 $H:T_yY\to T_yY$ 和交叉协方差 $C:T_xX\to T_yY$：

$$
H=\int V_y\otimes V_y\,d\mu_x,\qquad
C(v)=\int V_y\langle U_x,v\rangle\,d\mu_x.
\tag{40.6}
$$

$H$ 的迹为一，特征值严格在零和一之间：对每个单位 $w$，$\int\langle V_y,w\rangle^2$ 严格大于零且小于一，因为目标方向分布全支撑。由 Busemann Hessian 公式，(40.5) 的左边对 $y$ 的协变导数是 $I-H$。沿源方向 $v$ 对隐式方程微分，同时用 (40.4) 处理测度变化，得

$$
0=(I-H)dF_h(v)-(n-1)C(v).
$$

由正定性可以解出

$$
\boxed{dF_h=(n-1)(I-H)^{-1}C.}
\tag{40.7}
$$

该公式的符号依赖于两个方向都用 Busemann 梯度，而不是其中一个换成朝向边界的切向量。若 $h$ 是恒等且 $y=x$，则 $H=C=I/n$，右边恰是恒等映射，是一个立即可做的核对。

## 40.5 协方差之间的 Cauchy–Schwarz 约束

对目标切向量 $w$ 和源切向量 $v$，Cauchy–Schwarz 给

$$
|\langle w,Cv\rangle|^2
\le \left(\int\langle w,V_y\rangle^2d\mu_x\right)
     \left(\int\langle v,U_x\rangle^2d\mu_x\right)
=\frac1n\langle Hw,w\rangle\|v\|^2.
$$

对单位 $v$ 取上确界，得到自伴算子不等式

$$
\boxed{CC^*\le H/n.}
\tag{40.8}
$$

于是 $nH^{-1/2}CC^*H^{-1/2}$ 为半正定且所有特征值不大于一，取行列式得到 $|\det C|\le n^{-n/2}\sqrt{\det H}$。结合 (40.7)，相对于源和目标双曲 Riemann 体积的绝对 Jacobian 满足

$$
|\operatorname{Jac}F_h(x)|
\le \frac{(n-1)^n}{n^{n/2}}\frac{\sqrt{\det H}}{\det(I-H)}.
\tag{40.9}
$$

因此无穷多边界方向的积分估计，已经归结为一个只涉及 $n$ 个正特征值、它们之和为一的代数优化问题。下一章将证明，当 $n\ge3$，这一代数右边总不超过一，并刻画取等时发生了什么。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 在 Lorentz 模型令 $x=(\cosh s,\sinh s\,e_1)$，求视觉密度关于 $\xi_1$ 的表达及沿正、负 $e_1$ 方向的密度比。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 由单位球均匀测度的对称性计算 $\int \xi_i\xi_j\,d\sigma$。再用 (40.4) 验证视觉密度的导数总质量为零。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 若 $h$ 来自等距映射 $a:X\to Y$，证明 $H=I/n$ 且 $C=(da)_x/n$，从而利用 (40.7) 恢复 $dF_h=da$。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 假设在某个点上目标方向协方差为 $H=\operatorname{diag}(1/2,1/4,1/4)$（$n=3$）。由 (40.8) 对任意 $w$ 写出 $\|C^*w\|^2$ 上界，并求 $|\det C|$ 上界。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 说明为什么 $H$ 的任一特征值等于一都会使目标方向测度集中在两个相反方向，并解释为什么边界同胚推前的视觉测度排除了这一点。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
