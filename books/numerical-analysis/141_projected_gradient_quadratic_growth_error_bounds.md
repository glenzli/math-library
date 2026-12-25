# 第一百四十一章 凸约束问题二次增长、投影误差界与非单调线性率

上一章给出强凸目标的非单调谱投影线性率。但许多目标在最优解集合的平行方向没有曲率，例如秩亏最小二乘，仍可能在垂直方向具有足够的函数增长。本章以到解集合的距离为核心，证明二次增长与可计算的投影残差误差界互相蕴含，并将线性收敛升级为向某个最优点的有限长度收敛，而不要求解唯一。

## 141.1 凸问题的二次增长条件

保持闭凸非空可行集 $C\subset\mathbb R^d$、凸可微目标 $f$，其梯度全局 $L$-Lipschitz，$L>0$，且最优点集合 $X_*=\{x\in C:f(x)=f_*\}$ 非空。$X_*$ 闭凸，所以到它的 Euclidean 投影有定义。固定初始可行子水平集 $\mathcal L=\{x\in C:f(x)\le f(x_0)\}$，假设存在 $\mu>0$ 使

$$
\boxed{f(x)-f_*\ge\frac{\mu}{2}\operatorname{dist}(x,X_*)^2\qquad(x\in\mathcal L).}
$$

这称为该子水平集上的二次增长条件，弱于强凸。例如 $C=\mathbb R^2$、$f(x_1,x_2)=x_1^2/2$，最优集合为整条 $x_2$ 轴，二次增长常数可取1，却并非强凸，任一非空子水平集在平行方向都无界。

记 $y_b=P_C(x-b\nabla f(x))$、$d_b=y_b-x$、$\mathcal G_b(x)=-d_b/b$。为区分可变谱尺度与这里固定的误差界尺度，取 $0<b\le1/L$。由第139章方向不等式和光滑下降引理，

$$
f(y_b)\le f(x)+\nabla f(x)^Td_b+\tfrac L2\|d_b\|^2
\le f(x)-\frac1{2b}\|d_b\|^2.
$$

因此从 $\mathcal L$ 的任何点做此固定投影步仍在 $\mathcal L$，同时有 $f(x)-f_*\ge(b/2)\|\mathcal G_b(x)\|^2$。这一固定步的单调下降仅用于本章误差界推导，实际谱迭代仍可以采用不同尺度和非单调参考。

## 141.2 从二次增长到残差误差界

由投影条件，

$$
n_b=\frac{x-y_b}{b}-\nabla f(x)\in N_C(y_b).
$$

令 $v_b=\nabla f(y_b)+n_b$。它满足

$$
\|v_b\|\le (1+bL)\|\mathcal G_b(x)\|.
$$

当 $z\in X_*$，凸性给 $f(z)\ge f(y_b)+\nabla f(y_b)^T(z-y_b)$，而法锥 $n_b^T(z-y_b)\le0$，故 $f(y_b)-f_*\le v_b^T(y_b-z)$。取 $z=P_{X_*}y_b$，得到

$$
\frac{\mu}{2}\operatorname{dist}(y_b,X_*)^2
\le f(y_b)-f_*
\le \|v_b\|\operatorname{dist}(y_b,X_*).
$$

二次增长可用是因为第1节已证 $y_b\in\mathcal L$。若距离非零，约去一个因子即 $\operatorname{dist}(y_b,X_*)\le2\|v_b\|/\mu$；距离为零时同样成立。再用 $x$ 到 $y_b$ 的距离，

$$
\boxed{
\operatorname{dist}(x,X_*)\le
\left[b+\frac{2(1+bL)}{\mu}\right]\|\mathcal G_b(x)\|
\qquad(x\in\mathcal L).
}
$$

因此在已知增长常数时，投影残差给出无需已知 $f_*$ 的距离上界。它控制的是到整个最优集合的距离，不应把它解释为距某个事先指定的最优点的距离；若最优点唯一，才自动等于后者。

## 141.3 反向推导及尺度转移

反过来，假设在同一 $\mathcal L$ 上已有固定投影误差界

$$
\operatorname{dist}(x,X_*)\le B\|\mathcal G_b(x)\|,\qquad B>0 .
$$

由第1节固定步下降 $f(x)-f_*\ge(b/2)\|\mathcal G_b(x)\|^2$，立即得到二次增长

$$
f(x)-f_*\ge\frac b{2B^2}\operatorname{dist}(x,X_*)^2 .
$$

所以在当前凸光滑设定、并取 $0<b\le1/L$ 的固定尺度时，二次增长和投影误差界可互相导出显式常数，不要求子水平集有界。如果缺少凸性，上一节通过最优点使用的全局一阶下界不能直接成立。

此外由第139章尺度单调性，对任何 $a>0$，

$$
\|\mathcal G_b(x)\|\le\max(1,a/b)\|\mathcal G_a(x)\|.
$$

当 $a\le b$ 用梯度映射范数非增；当 $a>b$ 则用投影位移范数非减，$\|\mathcal G_b\|=\|d_b\|/b\le\|d_a\|/b$。因此若 $a\in[\underline a,\overline a]$，固定尺度误差界可转为对实际可变尺度梯度映射的统一误差界，常数至多乘 $\max(1,\overline a/b)$。这不要求 $a$ 本身小于 $1/L$；只有作为误差界证明基准的 $b$ 需要这个限制。

## 141.4 二次增长下非单调谱迭代的线性参考率

考虑第139章的平均参考谱投影迭代，$a_k\in[\underline a,\overline a]$、线搜索分数 $\tau_k\ge\tau_{\min}>0$，且 $0\le\eta_k\le\bar\eta<1$。所有迭代点在 $\mathcal L$ 内。记 $\Delta_k=f(x_k)-f_*$、$h_k=-\nabla f(x_k)^Td_{a_k}\ge0$，并取 $z_k=P_{X_*}x_k$。第140章投影模型比较给任意 $0\le\theta\le1$，

$$
h_k\ge\theta\Delta_k-\frac{\theta^2}{2a_k}\|x_k-z_k\|^2 .
$$

这里由二次增长，$\|x_k-z_k\|^2\le2\Delta_k/\mu$。故取 $\theta=\min(1,\mu\underline a/2)>0$，有

$$
\boxed{h_k\ge\theta(1-\theta/(a_k\mu))\Delta_k
\ge(\theta/2)\Delta_k.}
$$

沿用第140章记号 $R_k=C_k-f_*$、$T_k=C_k-f(x_{k+1})$、$q_0=\sigma\tau_{\min}$、$B_0=L\overline a/2$、$\omega_0=q_0/(q_0+B_0)$。该章已经证明

$$
T_k\ge q_0h_k,\qquad T_k\ge\omega_0(R_k-\Delta_k).
$$

设 $A_0=q_0\theta/2$，于是 $\Delta_k\le T_k/A_0$、$R_k-\Delta_k\le T_k/\omega_0$。相加并用参考更新公式 $R_k-R_{k+1}=T_k/Q_{k+1}$、$Q_{k+1}\le(1-\bar\eta)^{-1}$，得到

$$
R_{k+1}\le(1-\gamma)R_k,\qquad
\gamma=(1-\bar\eta)\frac{A_0\omega_0}{A_0+\omega_0}\in(0,1).
$$

从而

$$
\boxed{f(x_k)-f_*\le (1-\gamma)^k(f(x_0)-f_*).}
$$

线性率不再依赖强凸性或单点有界距离假设，因为二次增长提供到最近最优点的比例距离界。若初始目标差为0，初始即最优，迭代停止。

## 141.5 有限长度与向某个最优点的线性收敛

令 $D_0=f(x_0)-f_*$、$q=\sqrt{1-\gamma}<1$。二次增长给 $\operatorname{dist}(x_k,X_*)\le \sqrt{2D_0/\mu}\,q^k$。要真正证明点列收敛，还需控制沿最优集合的漂移。对最近最优点 $z_k$，其最优投影固定点关系对任意 $a_k>0$ 都成立：

$$
z_k=P_C(z_k-a_k\nabla f(z_k)).
$$

利用投影非扩张性及梯度 Lipschitz 性，

$$
\|P_C(x_k-a_k\nabla f(x_k))-z_k\|
\le(1+a_k L)\|x_k-z_k\|.
$$

于是 $\|d_{a_k}\|\le(2+\overline a L)\operatorname{dist}(x_k,X_*)$，实际线搜索分数至多1，故

$$
\|x_{k+1}-x_k\|\le
M_0 q^k,\qquad M_0=(2+\overline a L)\sqrt{2D_0/\mu}.
$$

因几何级数可和，点列 Cauchy，在有限维空间中有极限 $x_\infty$；由闭可行性和目标连续性或距离收敛知 $x_\infty\in X_*$。进一步对所有 $k$，

$$
\boxed{\|x_k-x_\infty\|\le \frac{M_0 q^k}{1-q}.}
$$

因此即使最优点不唯一，整个迭代点列也线性收敛至某一个最优点。这一结论比单纯目标值线性收敛更强，关键是固定点关系提供了步长和到解集距离的上界。它并未选择事先指定的解或距离初始点最近的解；若需要选择特定最优点，还得另行加入相应锚定策略。

## 习题

<div data-mb-exercise="ch141-ex01">

证明固定投影尺度 $0<b\le1/L$ 保证真实目标下降并保持子水平集；给出非强凸但有二次增长的例子。

</div>

<div data-mb-exercise="ch141-ex02">

由点态法锥残差推导二次增长下的固定投影误差界，并说明已验收的距离对象为何是解集合。

</div>

<div data-mb-exercise="ch141-ex03">

证明固定投影误差界反向蕴含二次增长，并利用尺度单调性将误差界推广到裁剪区间内全部试探尺度。

</div>

<div data-mb-exercise="ch141-ex04">

用最近最优点比较局部模型，推导线性方向进展及非单调平均参考的线性率。

</div>

<div data-mb-exercise="ch141-ex05">

由投影固定点与非扩张性证明迭代步长的几何衰减、有限长度及向某一最优点的线性收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十一章)
