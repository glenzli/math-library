# 第十七章　从边界一点算出球内极小曲面的面积下界

赤道盘的面积是 $\pi$。如果不再要求曲面是圆盘，允许有更多边界圈或把手，它能不能靠近球面，只占很小的一块面积？自由边界排除了这种做法，但以球心为中心直接套用无边界的面积单调性并不合理：曲面不一定经过球心，边界又会给散度积分添一项。本章把比较场的奇点放到曲面的边界点，让它沿着整个外球面都没有余法向通量。留下的内侧小半圈恰好贡献 $\pi$，而与这个下界的差，能写成偏离平面的一个非负积分。

## 17.1 选择一个不向球外流的比较场

设 $\Sigma$ 是 $\mathbb R^n$（$n\ge2$）的闭单位球中紧、连通、$C^3$ 嵌入的二维极小曲面，边界非空；内部在开球中，边界在单位球面上，且正交相交。记 $dA$ 和 $d\ell$ 为诱导面积、弧长，沿原边界外单位余法向 $\nu$ 满足 $\nu(x)=x$。固定 $y\in\partial\Sigma$，定义
$$
W_y(x)=\tfrac12 x-\frac{x-y}{|x-y|^2},\qquad x\ne y.
\tag{17.1}
$$
对固定的 $x$，上标 $\perp_x$ 表示投影到 $T_x\Sigma$ 的正交补。

**引理 17.1（球面通量和切向迹）。** 若 $|x|=1$ 且 $x\ne y$，则 $\langle W_y(x),x\rangle=0$。在曲面上，
$$
\operatorname{div}_\Sigma W_y(x)
=1-2\frac{|(x-y)^{\perp_x}|^2}{|x-y|^4},
\tag{17.2}
$$
其中 $\operatorname{div}_\Sigma W_y$ 表示环境导数沿曲面正交切基取迹。

**证明。** 因 $|y|=1$，球面上有 $\langle x-y,x\rangle=|x-y|^2/2$，所以 (17.1) 的两个径向分量抵消。记 $v=x-y$、$\rho=|v|$。将 $v/\rho^2$ 沿曲面单位切向量 $e$ 微分，与 $e$ 作内积得 $\rho^{-2}-2\langle v,e\rangle^2\rho^{-4}$。沿两条正交单位切向量相加，用 $\sum_e\langle v,e\rangle^2=\rho^2-|v^{\perp_x}|^2$，只剩 $2|v^{\perp_x}|^2/\rho^4$。而 $x/2$ 在切平面上的导数迹为一，于是得到 (17.2)。两个切方向恰好抵消了奇异项中的 $\rho^{-2}$；这一现象解释了为何这个简式适合二维曲面。

在极小曲面上，(17.2) 等于切向投影 $W_y^\top$ 的内蕴散度。事实上，任取局部切向正交标架 $e_1,e_2$，法向部分贡献
$$
\sum_{j=1}^2\langle D_{e_j}W_y^\perp,e_j\rangle
=-\left\langle W_y^\perp,\sum_{j=1}^2(D_{e_j}e_j)^\perp\right\rangle=0
$$
（极小性正是末尾的法向迹为零）。因此可对切向投影用曲面散度定理；沿边界的通量仍可写作 $\langle W_y,\nu\rangle$。

## 17.2 只挖掉边界上的一个半圆

**定理 17.2（二维自由边界的锐面积下界）。** 在上述条件下，对每个 $y\in\partial\Sigma$ 都有
$$
\operatorname{area}(\Sigma)-\pi
=2\int_\Sigma\frac{|(x-y)^{\perp_x}|^2}{|x-y|^4}\,dA(x).
\tag{17.3}
$$
从而面积至少为 $\pi$，且等号当且仅当 $\Sigma$ 是通过球心的平面圆盘；边界总长至少为 $2\pi$，并有相同的等号情形。

**证明（先算小边缘）。** 在 $y$ 处取一个边界参数图 $X$，把平面上半圆盘送到曲面，直径映到原边界，且 $X(0)=y$。可使 $DX(0)$ 为线性等距：先把边界坐标速度归一，再给横向坐标速度减去其切向分量后归一，这样的线性换元仍保留参数半平面。去掉坐标半圆盘 $r<\epsilon$ 的像，得到带分段光滑边界的 $\Sigma_\epsilon$。沿新小弧固定 $r=\epsilon$，记 $e_r,e_\theta$ 为参数平面的单位极坐标标架。泰勒展开及 $DX(\epsilon e_r)=DX(0)+O(\epsilon)$ 给
$$
X-y=\epsilon\,DX(0)e_r+O(\epsilon^2),
\qquad d\ell=\bigl(\epsilon+O(\epsilon^2)\bigr)\,d\theta
\quad (0\le\theta\le\pi).
$$
新小弧的外余法向朝向挖去的部分。把径向导向量正交化到弧的垂线再单位化，可得 $\nu_\epsilon=-DX(0)e_r+O(\epsilon)$，因为 $DX(\epsilon e_r)e_r$ 与 $DX(\epsilon e_r)e_\theta$ 在极限是正交单位向量。各项估计对 $\theta$ 一致。代入 (17.1)，奇异项给出
$$
\langle W_y,\nu_\epsilon\rangle=\epsilon^{-1}+O(1),
\qquad
\lim_{\epsilon\downarrow0}\int_{\text{新小弧}}\langle W_y,\nu_\epsilon\rangle\,d\ell=\pi .
$$
外指向挖缺的方向给了正号；参数角度只走 $\pi$ 而非 $2\pi$，因为这个点在边界。嵌入性保证只需挖这一处来去掉全部奇点。

**证明（把通量变成面积差）。** 在 $\Sigma_\epsilon$ 上积分 (17.2)，由散度定理得到总通量。旧边界部分由 $\nu=x$ 和引理 17.1 不贡献，新小弧的通量趋于 $\pi$。另一方面 $\operatorname{area}(\Sigma_\epsilon)\to\operatorname{area}(\Sigma)$，非负被积函数在递增的 $\Sigma_\epsilon$ 上的积分，由单调收敛传到全曲面（单点略去）；由总通量极限可知积分有限，得到 (17.3)。

**证明（等号只可能是赤道盘）。** 若面积等于 $\pi$，则对每个固定的边界点 $y$，非负连续的偏差在曲面内部处处为零，也就是 $x-y\in T_x\Sigma$ 对所有内部 $x$ 成立。选三个不同边界点 $y_0,y_1,y_2$；它们在单位球面上，不能共线。两向量 $y_1-y_0,y_2-y_0$ 都在每个内部切平面中，所以这些切平面平行于同一个二维线性平面，边界处也由连续性成立。沿曲面路径积分切向量，利用连通性，曲面位于一个仿射平面里。任一边界点的位置向量又平行于这个平面（$\nu=x$），所以该平面过原点。内部在开赤道盘内是开集，由嵌入和紧性也相对闭，故等于整个开盘，取闭包得到赤道盘。反过来赤道盘的偏差积分处处为零，面积恰为 $\pi$。边界长度及其等号条件来自[命题 15.1](15_free_boundary_catenoid_and_steklov_modes.md)的 $\operatorname{length}(\partial\Sigma)=2\operatorname{area}(\Sigma)$，因为那一证明在任意环境维数同样成立。

这个下界不需要指定曲面的拓扑；而[第十六章](16_hopf_differential_and_free_boundary_disks.md)是在圆盘参数的先验条件下直接判定唯一的曲面。这里的比较场是 [Brendle 锐面积下界](https://arxiv.org/abs/1108.4544) 在二维的形式；高维极小子流形需调整奇异场以维持球面零通量。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 把 (17.1) 改为 $a x-b(x-y)/|x-y|^2$，问在单位球面上何时没有法向通量。对 $m$ 维切平面求该场的切向迹，再解释为何 $m>2$ 时，照用同一个二次分母与边界小半球不能得到非零的通量下界。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在单位赤道盘取 $y=(1,0)$，直接用球形截取 $|x-y|=\epsilon$（不是参数图的半圆）计算挖去小块后的内弧通量，验证它趋于 $\pi$。可把弧的方向角以 $-y$ 为轴测量。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 把容器改成半径 $R>0$ 的球，球心仍为原点，并取 $|y|=R$。构造首项为 $x/2$ 的新比较场，求面积差的精确尺度公式，继而给出面积与边界长的下界。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 在定理 17.2 的条件下，由 $\int_{\partial\Sigma}y\,d\ell(y)=0$ 和 (17.3) 证明
$$
\int_\Sigma|x^{\perp_x}|^2\,dA(x)
\le8\bigl(\operatorname{area}(\Sigma)-\pi\bigr).
$$
提示：对 $y$ 按归一化边界弧长平均，使用 $|x-y|\le2$，再展开一个平方。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 改成紧的光滑自由边界极小浸入，面积按参数计，假设内部仍落在开球中。若一个边界像点 $y$ 有 $k$ 个不同原像，修改挖小半圆的论证，证明面积至少为 $k\pi$。说明为何同一个像点的不同参数片必须分别计算，不能由像集的面积替代。

</div>

[查看本章题解](SOLUTIONS.md#第十七章)
