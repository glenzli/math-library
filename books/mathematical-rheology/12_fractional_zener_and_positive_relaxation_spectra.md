# 第十二章　从有限的初始模量，怎样得到幂律的松弛尾部

第八章把纯幂律写成许多松弛速率的叠加，但它在零时刻发散，不能用一个有限的瞬时模量描述。另一种模型是在短时把总谱质量控制在一个有限数内，仍保留足够多的极慢速率，因此长时有幂律尾部。本章不先假定某条曲线的谱是正的，而是从它的 Laplace 变换出发计算整张速率谱，再据此核对时间衰减与频域损耗。

## 12.1 分数次幂的负实轴边界给出权重

给定 $0<\alpha<1,\ \lambda>0$，考虑函数
$$
F(z)=\frac{z^{\alpha-1}}{z^\alpha+\lambda},
$$
幂在 $\mathbb C\setminus(-\infty,0]$ 上取主支。因为 $|\arg(z^\alpha)|<\alpha\pi<\pi$，分母不在该域内消失。记 $\phi=\pi\alpha$。

**定理 12.1（分数阶松弛的正速率谱）。** 对 $s>0$，
$$
F(s)=\int_0^\infty\frac{w_{\alpha,\lambda}(a)}{s+a}\,da,\qquad
w_{\alpha,\lambda}(a)=
 \frac{\lambda\sin\phi}{\pi}
 \frac{a^{\alpha-1}}{a^{2\alpha}+2\lambda a^\alpha\cos\phi+\lambda^2}.
\tag{12.1}
$$
该权重处处为正，且其积分为一。

**证明。** 从割线的上侧趋近 $-a$ 时，$z^\alpha=a^\alpha e^{i\phi}$，$z^{\alpha-1}=-a^{\alpha-1}e^{i\phi}$。把分子分母乘上分母的共轭，得到
$$
-\operatorname{Im} F(-a+i0)/\pi=w_{\alpha,\lambda}(a).
$$
用围绕负实轴割线的钥匙孔围道对 $F(z)/(z-s)$ 应用柯西积分公式：大圆贡献为 $O(R^{-1})$，因为 $F(z)=O(1/|z|)$；绕零的小圆贡献为 $O(r^\alpha)$，因为 $F(z)=O(|z|^{\alpha-1})$。可先在有限的 $r,R$ 内令上下行线贴近割线，再送 $r\downarrow0,R\uparrow\infty$。上行线从 $-R$ 指向 $-r$、下行线反向，且两侧值互为共轭，故剩余的差正是 $2\pi i\int_r^R w_{\alpha,\lambda}(a)/(s+a)\,da$。端点收敛由 $w_{\alpha,\lambda}(a)=O(a^{\alpha-1})$ 在零附近、$O(a^{-\alpha-1})$ 在无穷处保证。这给（12.1）。分母为 $|\lambda+a^\alpha e^{i\phi}|^2$，故权重严格为正。两边乘 $s$，令 $s\to+\infty$，由单调收敛及 $sF(s)\to1$ 得总谱质量为一。

## 12.2 从谱得到松弛函数，并核对长时极限

定义
$$
Y_{\alpha,\lambda}(t)=\int_0^\infty e^{-at}w_{\alpha,\lambda}(a)\,da,\qquad t\ge0 .
$$
由质量一和支配收敛，$Y(0)=1$，且 $Y(t)\downarrow0$；对 $t>0$ 的每阶导数可以在积分内计算，因此 $(-1)^jY^{(j)}(t)\ge0$。按 Tonelli 对 $t$ 作 Laplace 变换，结果就是（12.1）的 $F(s)$。

**命题 12.2（Caputo 方程与长尾）。** 令
$$
({}^{\rm C}D^\alpha Y)(t)
=\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-u)^{-\alpha}Y'(u)\,du .
$$
则 $Y$ 满足 ${}^{\rm C}D^\alpha Y=-\lambda Y$、$Y(0)=1$，且
$$
\lim_{t\to\infty} t^\alpha Y_{\alpha,\lambda}(t)
  = \frac{\Gamma(\alpha)\sin(\pi\alpha)}{\pi\lambda}.
\tag{12.2}
$$

**证明。** 从正谱和 Tonelli，
$\int_0^T (-Y'(u))du=\int(1-e^{-aT})w(a)da=1-Y(T)$，且同一积分在任意子区间给 $Y$ 的增量，所以 $Y$ 在每个紧时段上绝对连续。Caputo 积分在 $t>0$ 有意义：分开靠近零的 $Y'$ 可积段和靠近 $t$ 的弱奇异核；同样分割并支配收敛可见结果在 $t>0$ 连续。对该积分作 Laplace 变换，核的变换为 $s^{\alpha-1}$，而 $Y'$ 的变换为 $sF(s)-Y(0)$，所以结果是 $s^\alpha F(s)-s^{\alpha-1}=-\lambda F(s)$。所有卷积换序绝对收敛，因为 $Y'$ 可积而核加指数后可积。由 Laplace 变换唯一性及正时刻的连续性，得到方程。若在有界且局部绝对连续、导数乘任意正指数衰减权后可积的函数类里求解，同一变换也给唯一解。

最后把 $a=x/t$ 代入谱式。$t^{\alpha-1}w(x/t)$ 逐点趋于 $(\sin\phi/(\pi\lambda))x^{\alpha-1}$。分母恒有下界 $\lambda^2\sin^2\phi$，故乘 $e^{-x}$ 后可用常数倍 $e^{-x}x^{\alpha-1}$ 支配，积分得到（12.2）。

若按特殊函数记号写，这个 $Y$ 是 $E_\alpha(-\lambda t^\alpha)$，其中 $E_\alpha(z)=\sum_{j=0}^\infty z^j/\Gamma(1+\alpha j)$。级数在每个有限 $t$ 区间一致收敛（由 Gamma 函数的 Stirling 公式）；对 $s>\lambda^{1/\alpha}$，各项乘 $e^{-st}$ 的绝对积分之和是可和的几何级数。于是逐项 Laplace 变换给同一个 $F(s)$，由唯一性核对这个记号。正谱并非靠在交错级数里逐项辨认符号。

## 12.3 从同一个谱读出复模量

令 $G_0>G_\infty>0$，取松弛模量 $G(t)=G_\infty+(G_0-G_\infty)Y_{\alpha,\lambda}(t)$。前两端的模量恰为 $G_0,G_\infty$，长尾由（12.2）给出。依第五章，用 $s\widetilde G(s)$ 定义变换域模量 $M(s)$，有
$$
M(s)=G_\infty+(G_0-G_\infty)\frac{s^\alpha}{s^\alpha+\lambda}.
$$
在右半平面由解析延拓成立；到正虚轴的边界值取 $s=i\omega$、$\omega>0$。按第三章的谐振约定，设 $\vartheta=\pi\alpha/2$，便得到损耗
$$
E''(\omega)=
 \frac{(G_0-G_\infty)\lambda\omega^\alpha\sin\vartheta}
 {\omega^{2\alpha}+2\lambda\omega^\alpha\cos\vartheta+\lambda^2}>0 .
\tag{12.3}
$$
该表达仍是第七章意义下的非负损耗；同时正速率谱说明并非只有频域符号正确，时间松弛也能实现为正支路的连续和。

在 $\alpha=1/2$ 时，权重变成 $\lambda a^{-1/2}/[\pi(a+\lambda^2)]$，可通过 $a=x^2$ 把积分化为简单的高斯积分（见练习）。分数阶 Zener 模型及松弛、蠕变的谱可对照 [Mainardi 与 Spada 的论文](https://arxiv.org/abs/1110.3400)。这里限于标量线性记忆、一个分数阶指数及正模量差，不外推到一般分数阶本构。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**12.1** 当 $\alpha=1/2$ 时直接积分 $w_{1/2,\lambda}$，不使用定理 12.1 的单调收敛论证，验证其质量为一。

</div>

<div data-mb-exercise="ch12-ex02">

**12.2** 当 $\alpha=1/2$ 时，证明
$Y_{1/2,\lambda}(t)=e^{\lambda^2t}\operatorname{erfc}(\lambda\sqrt t)$，其中 $\operatorname{erfc}(x)=\frac{2}{\sqrt\pi}\int_x^\infty e^{-u^2}du$。提示：用 $a=x^2$，再计算 $Y'(t)-\lambda^2Y(t)$。

</div>

<div data-mb-exercise="ch12-ex03">

**12.3** 求式（12.3）在低、高频的两个主导幂次及系数，并求损耗唯一峰值所在的频率。

</div>

<div data-mb-exercise="ch12-ex04">

**12.4** 直接依据谱的换元证明 $Y_{\alpha,\lambda}(t)=Y_{\alpha,1}(\lambda^{1/\alpha}t)$，再用这个关系核对（12.2）中长尾系数如何随 $\lambda$ 变化。

</div>

<div data-mb-exercise="ch12-ex05">

**12.5** 用第五章的松弛、蠕变变换互逆求此模型的蠕变柔量 $J(t)$，把它写成常数加一个 $Y_{\alpha,\tilde\lambda}(t)$ 的倍数，并核对瞬时、长期两个极限。

</div>
