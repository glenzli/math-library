# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 按 $(u_1,u_2,\lambda)$ 的顺序求导，得到
$$
DF(0)=\begin{pmatrix}0&0&-1\\-1&1&0\end{pmatrix}.
$$
两行线性无关，故秩为 $2$。核向量的第三个分量为零，前两个分量相等。因此符合朝向要求的单位向量是 $t=(1,1,0)/\sqrt2$。按命题 1.3 的增广矩阵写法，把 $t^\top$ 放在最后一行，得到
$$
A(0)=
\begin{pmatrix}
0&0&-1\\
-1&1&0\\
1/\sqrt2&1/\sqrt2&0
\end{pmatrix}.
$$
预测点是 $(h/\sqrt2,h/\sqrt2,0)$。对校正点，截面方程是 $(u_1+u_2)/\sqrt2=h$。原方程又要求 $u_2=u_1$、$\lambda=u_1^2$，所以唯一的交点是
$$
\left(\frac{h}{\sqrt2},\frac{h}{\sqrt2},\frac{h^2}{2}\right).
$$
若改用 $p=\lambda$，则 $Dp(0)t$ 是 $t$ 的第三个分量，等于零，故不满足定义 1.1 的横截条件。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 第一种情形中，$DF(0,0)=(0,-1)$ 满秩，但 $Dp(0,0)=(0,1)$ 在核向量 $(1,0)$ 上取值为零，缺少横截性。给定 $p=s$ 后有 $\lambda=s$、$u^3=s$，所以对每个实数 $s$ 都有唯一解 $(\sqrt[3]{s},s)$。当 $s\ne0$ 时，第一分量在零点处的差商为 $\sqrt[3]{s}/s=|s|^{-2/3}$，没有有限极限，故解映射在零点不可微。沿原曲线，$\lambda=u^3$ 随 $u$ 严格增大，经过原点并不转向。

第二种情形中，$DF(u,\lambda)=2(u^2-\lambda)(2u,-1)$，所以 $DF(0,0)=0$，缺少满秩条件。不过 $(u^2-\lambda)^2=0$ 与 $\lambda=u^2$ 等价，加上 $u=s$ 后，唯一解为 $(s,s^2)$，是光滑的。命题 1.3 的满秩条件足以保证在横截条件下局部可解，但不是一条光滑解曲线能够被参数化的必要条件。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 在 $(1,1)$ 处，$DF=(2,-1)$，故所选方向为 $t=(1,2)/\sqrt5$。预测点为 $(1+h/\sqrt5,\,1+2h/\sqrt5)$。按定义 1.5，校正方程为
$$
\lambda=u^2,\qquad \frac{u+2\lambda-3}{\sqrt5}=h.
$$
消去 $\lambda$ 得 $2u^2+u-3-\sqrt5\,h=0$。有实根时，交点为 $(u_\pm(h),u_\pm(h)^2)$，其中
$$
u_\pm(h)=\frac{-1\pm\sqrt{25+8\sqrt5\,h}}4.
$$
记 $h_*=-25/(8\sqrt5)$。当 $h>h_*$ 时有两个交点；当 $h=h_*$ 时两个交点合为一个；当 $h<h_*$ 时没有实交点。取正号的一支在 $h=0$ 时给出 $u=1$，因此它是基点附近的校正支。另一支在 $h=0$ 时给出 $u=-3/2$，并不违反命题 1.3 的局部唯一性。

在双根处 $u=-1/4$、$\lambda=1/16$。此时 $DF=(2u,-1)$ 仍满秩。它的核由 $(1,2u)$ 张成，而原切片坐标的导数在这个向量上的值为 $(1+4u)/\sqrt5=0$。所以失效的是原来选定的切片方向，不是 $F$ 的满秩条件。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 按定义 1.5，$t^\top(X(\sigma)-x_0)=\sigma$，因此 $X'(\sigma)-t$ 与单位向量 $t$ 正交。又由命题 1.3，$X'(0)=t$，所以微积分基本定理给出 $\|X'(\sigma)-t\|\le M|\sigma|$。由正交分解可得
$$
0\le\|X'(\sigma)\|-1
=\frac{\|X'(\sigma)-t\|^2}{\|X'(\sigma)\|+1}
\le \frac{M^2}{2}\sigma^2.
$$
在以 $0,h$ 为端点的区间上按从小到大的顺序积分，左边得到弧长差，右边得到 $M^2|h|^3/6$。这对负步长也成立。

对例题 1.6，速度是 $\sqrt{1+4\sigma^2}$，且
$$
\sqrt{1+4\sigma^2}-1
=\frac{4}{\sqrt{1+4\sigma^2}+1}\,\sigma^2.
$$
当 $h\to0$ 时，$\sigma^2$ 前的因子在整个积分区间上一致趋于 $2$：这是因为该因子在零点连续，而区间上 $|\sigma|\le |h|$。区间上 $\sigma^2$ 的积分为 $|h|^3/3$，故所求极限为 $2/3$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记增广残差为 $G_h(x)=(F(x),p_t(x)-h)$，记其导数为 $A(x)=DG_h(x)$。矩阵 $A(x)$ 与 $h$ 无关。由于 $DF(x_0)$ 满秩，且 $Dp_t(x_0)t=1$，按命题 1.3 的证明，$A(x_0)$ 可逆。由行列式和逆矩阵在可逆处的连续性，可取以 $x_0$ 为中心的闭球 $B$，半径为 $R>0$，使 $B\subset\Omega$，且在 $B$ 上 $A(x)$ 可逆、$\|A(x)^{-1}\|\le K$。这里矩阵范数取欧氏范数诱导的算子范数。因为 $F$ 为 $C^2$，$A$ 的导数在这个闭球上有界。沿球内线段积分，存在 $M\ge0$ 使
$$
\|A(x)-A(y)\|\le M\|x-y\|,\qquad x,y\in B.
$$
这两个界都与 $h$ 无关。

记命题 1.3 给出的校正点为 $x_*=X(h)$。由 $X(0)=x_0$ 和连续性，充分小的 $|h|$ 保证 $\|x_*-x_0\|\le R/2$。对任意 $x\in B$，记 $e=x-x_*$，记其牛顿更新为 $N_h(x)=x-A(x)^{-1}G_h(x)$。因为 $G_h(x_*)=0$，沿 $x_*+\theta e$ 对 $G_h$ 积分可得
$$
N_h(x)-x_*=
A(x)^{-1}\int_0^1
\bigl[A(x)-A(x_*+\theta e)\bigr]e\,d\theta.
$$
积分中的矩阵差至多为 $M(1-\theta)\|e\|$，于是
$$
\|N_h(x)-x_*\|\le \frac{KM}{2}\|x-x_*\|^2.
$$

取 $C=1+KM/2$，再取 $0<\rho\le R/2$ 使 $C\rho\le1/2$。当 $|h|$ 足够小时，预测点与 $x_*$ 都趋于 $x_0$，故 $\|x_{\mathrm{pred}}-x_*\|\le\rho$。任何距 $x_*$ 不超过 $\rho$ 的点都在 $B$ 内，因而牛顿步有定义，并把误差缩到原来的至多一半。归纳可知，所有迭代点都留在这个范围内，误差趋于零，并且每步都满足题中的二次误差估计。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1**

平衡点只有 $-1$ 和 $1$。除去 $x=-1$，平方因子为正，所以箭头由 $1-x$ 的符号决定。在 $(-\infty,-1)$、$(-1,1)$、$(1,\infty)$ 上，箭头依次向右、向右、向左。

由命题 2.2，$-1$ 吸引左侧、排斥右侧，因而不稳定；$1$ 两侧都吸引，局部渐近稳定。从 $-2$ 出发，解单调增加并趋于 $-1$；从 $0$ 出发，解单调增加并趋于 $1$。对这两个初值，均可在相应平衡点处取命题 2.2 中的 $r=3/2$，所以解一直正向存在。两者都不能在有限时间到达极限点，否则从到达时刻往回用唯一性，解就必须一直等于该平衡点。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2**

实数的立方与原数同号，并且仅在原数为零时为零。因此，对每个固定的 $\lambda$，两式的平衡点和箭头全都相同。各平衡点都是孤立的，由命题 2.2，两式的局部稳定性也完全相同，包括 $\lambda=0$ 时的单侧吸引。不过
$$
\frac{\partial}{\partial x}(F^3)=3F^2F_x
$$
在第二式的每个平衡点处都为零，不能用非零斜率判据来读它的相线。

当 $\lambda=0$ 时，两式分别是 $\dot x=-x^2$ 和 $\dot x=-x^6$。从 $a>0$ 出发，解在有限时间内保持为正。在第一式中有 $\frac{d}{dt}x^{-1}=1$，在第二式中有 $\frac{d}{dt}x^{-5}=5$。代入初值，得到
$$
x_F(t)=(a^{-1}+t)^{-1},\qquad
x_{F^3}(t)=(a^{-5}+5t)^{-1/5},\qquad t\ge0.
$$
前者按 $t^{-1}$ 的量级趋于零，后者按 $t^{-1/5}$ 的量级趋于零。箭头相同，并不意味着运动的速度相同。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3**

对 $\lambda\ne0$，因子 $2+x^2$ 恒正，故只有两个平衡点 $0$ 和 $\lambda^m$。在两点处的状态导数分别为
$$
2\lambda^m,\qquad -(2+\lambda^{2m})\lambda^m.
$$
由命题 2.3，若 $\lambda^m>0$，零支两侧排斥，另一支局部渐近稳定；若 $\lambda^m<0$，零支局部渐近稳定，另一支两侧排斥。$\lambda=0$ 时，唯一的平衡点为 $0$，右端在其两侧都为负，故吸引右侧、排斥左侧，不稳定。

$m$ 为偶数时，$\lambda^m$ 在临界值两侧都为正，两支不交换稳定性。$m$ 为奇数时，$\lambda^m$ 变号，两支交换稳定性。因为 $m\ge2$，两支在 $\lambda=0$ 处的导数都为零，不满足命题 2.6 的不等斜率条件。奇数 $m$ 的情形说明：即使两支相切，只要它们仍然颠倒次序，也可能发生交换。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4**

在给定状态区间内，$y=2\sin(x/2)$ 严格递增，将 $(-\pi,\pi)$ 映到 $(-2,2)$。由 $2(1-\cos x)=y^2$ 和链式法则，
$$
\dot y=\cos(x/2)(y^2-\lambda)
      =\sqrt{1-y^2/4}\,(y^2-\lambda).
$$
根号因子在区间内严格为正，所以箭头与例 2.8 中 $\lambda-y^2$ 的箭头相反。由于坐标变换递增，$y$ 轴上的左右也就是 $x$ 轴上的左右。

当 $\lambda<0$ 时没有平衡点。当 $\lambda=0$ 时，唯一的平衡点 $x=0$ 两侧箭头都向右，故吸引左侧、排斥右侧，不稳定。当 $0<\lambda<1$ 时，两个平衡点是
$$
x_-=-2\arcsin(\sqrt{\lambda}/2),\qquad
x_+=2\arcsin(\sqrt{\lambda}/2).
$$
由 $y^2-\lambda$ 的符号，两个零点外侧向右，两点之间向左。按命题 2.2，$x_-$ 局部渐近稳定，$x_+$ 两侧排斥且不稳定。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5**

记 $F(x,\lambda)=b+\lambda x-x^3$。当 $\lambda\le0$ 时，$\lambda x$ 不增而 $-x^3$ 严格递减，所以 $F$ 严格递减。又因 $F(0,\lambda)=b>0$，而 $x\to+\infty$ 时 $F(x,\lambda)\to-\infty$，故恰有一个正根。根处 $F_x=\lambda-3x^2<0$，由命题 2.3，它局部渐近稳定。

当 $\lambda>0$ 时，令 $s=\sqrt{\lambda/3}$。$F$ 在 $(-\infty,-s)$ 上递减，在 $(-s,s)$ 上递增，在 $(s,\infty)$ 上递减，两个驻点的函数值为
$$
F(-s,\lambda)=b-2s^3,\qquad F(s,\lambda)=b+2s^3>0.
$$
因此，唯一可能使根数改变的是 $b-2s^3=0$。记
$$
s_c=(b/2)^{1/3},\qquad \lambda_c=3s_c^2.
$$

- 若 $0<\lambda<\lambda_c$，极小值也为正，故只有 $(s,\infty)$ 内的根。该根处 $F_x<0$，局部渐近稳定。连同 $\lambda\le0$ 的情形，所有 $\lambda<\lambda_c$ 都只有一个局部渐近稳定的平衡点。
- 若 $\lambda>\lambda_c$，极小值为负。结合 $F$ 在负无穷处趋于正无穷、在正无穷处趋于负无穷，三个单调区间各有一个根。两个外侧根处 $F_x<0$，局部渐近稳定；中间根处 $F_x>0$，两侧排斥且不稳定。
- 若 $\lambda=\lambda_c$，有 $F(x,\lambda_c)=(2s_c-x)(x+s_c)^2$。正根 $2s_c$ 处 $F_x=-9s_c^2<0$，局部渐近稳定。双根 $-s_c$ 的两旁，右端都为正，由命题 2.2，它吸引左侧、排斥右侧，因而不稳定。

临界时相碰的只是两个负根，正根没有并入。在双根附近 $x\ne0$，平衡曲线可写成 $\lambda=x^2-b/x$。它在 $x=-s_c$ 处的一阶导数为零，二阶导数为 $2-2b/(-s_c)^3=6>0$，所以参数在此有严格的局部极小值。两根只在临界值的一侧出现，这是折点；原先叉形的中支 $x=0$ 在加上 $b$ 后已不是平衡支。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 与（3.1）比较，得 $a=1$、$b=-2$、$\omega=3$。取 $\rho=1/2$，有 $|b|\rho^2=1/2<3/2$，且 $|a|\rho^2=1/4$，可用命题 3.3。原点在 $\mu<0$ 时渐近稳定，在 $\mu\ge0$ 时不稳定。盘内只有在 $\mu<0$ 时才有周期轨道，这条轨道排斥两侧的解，且
$$
r_*=\sqrt{-\mu},\qquad
\Omega=3-2r_*^2=3+2\mu,\qquad
T=\frac{2\pi}{3+2\mu}.
$$

在 $\mu<0$ 时，半径方程是 $\dot r=r(r^2-r_*^2)$。从 $0<r(0)<r_*$ 出发，半径单调减小且不能越过零；其极限只能是零，因为若极限为正，右端会保持严格为负并远离零。从 $r_*<r(0)<1/2$ 出发，半径增大。右端在 $[r(0),1/2]$ 上有正下界，故解在有限时间内到达盘的边界并向外离开。在盘内，两种运动都伴随逆时针转动。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 由（3.2），$\dot r=-r^3$，$\dot\theta=1+r^2$。当 $r>0$ 时，$(r^{-2})'=2$。积分得到
$$
r(t)=\frac{r_0}{\sqrt{1+2r_0^2t}},\qquad
\theta(t)=\theta_0+t+\frac12\log(1+2r_0^2t).
$$
第二式来自对 $1+r_0^2/(1+2r_0^2t)$ 积分。这两个公式在所有 $t\ge0$ 上有效，且
$$
\lim_{t\to\infty}\sqrt t\,r(t)=\frac1{\sqrt2}.
$$
角度严格增加且趋于正无穷，所以解转过无穷多圈。但半径严格递减，任何两个不同时刻都不可能回到同一个状态。又因为 $r(t)\le r_0$ 且 $r(t)\to0$，初值足够近就会一直靠近原点，并最终趋于原点；按定义 3.2，原点渐近稳定。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 由（3.2），$\dot r=r(\mu-r^2)$，$\dot\theta=1-r^2$。和命题 3.3 的证明一样，周期解的正半径在最大值处满足 $\dot r=0$，标量方程的唯一性迫使它恒定。因此唯一候选是 $r_*=\sqrt\mu$，不需要先假定角速度为正。圆上的角速度是 $1-\mu$。当 $0<\mu<1$ 时圆轨道逆时针运行；当 $\mu>1$ 时顺时针运行。两种情况下最小周期都是 $2\pi/|1-\mu|$。当 $\mu=1$ 时，候选圆上两项导数均为零，圆上全是平衡点，没有周期轨道。

当 $\mu=1$ 时，$\dot r=r(1-r^2)$。从 $r_0>0$ 出发，半径被夹在 $r_0$ 和 $1$ 之间；若不恒为 $1$，它就单调趋向 $1$，因为区间内没有别的零点可作极限。又有 $\dot\theta=\dot r/r$，所以
$$
\theta(t)=\theta_0+\log\frac{r(t)}{r_0}
\longrightarrow \theta_0-\log r_0 .
$$
故解趋于单位圆上角度为 $\theta_0-\log r_0$ 的那个平衡点，角度按模 $2\pi$ 理解。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 取 $\rho=1/2$，则 $|b|\rho^2=0<\omega/2$，且 $\mu=\lambda^2<|a|\rho^2=1/4$。由命题 3.3，当 $\lambda=0$ 时，$\mu=0$ 且 $a<0$，原点渐近稳定，没有小周期轨道。当 $\lambda\ne0$ 时，$\mu>0$，原点不稳定，两侧都有渐近稳定的圆轨道，半径为 $\sqrt{\lambda^2}=|\lambda|$。由（3.2）可知，任何周期轨道的正半径都必须是 $\dot r=0$ 的正根，所以盘外也没有遗漏的周期轨道。

把临界振幅记为零后，振幅函数是 $|\lambda|$，在零点的左、右导数分别为 $-1$ 和 $1$，不可导。特征值为 $\lambda^2\pm 2i$，实部在零点两侧都为正，在零点为零，且对 $\lambda$ 的导数在那里也是零。这是实部碰到零，不是从一侧穿到另一侧。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 由（3.2），半径恒定的圆轨道满足 $\mu+a r_*^2=0$，角速度是 $\omega+b r_*^2$。两次测量都给出 $a=-\mu/r_*^2=-4$。对两次角速度作差，得
$$
b=\frac{11/4-47/16}{1/16-1/64}=-4,\qquad
\omega=\frac{47}{16}-\frac{b}{64}=3.
$$
在 $\mu=1/9$ 时，取 $\rho=1/2$，有 $|b|\rho^2=1<3/2$，且 $1/9<|a|\rho^2=1$，满足命题 3.3 的条件。由于 $a<0$，存在渐近稳定的小圆，其半径、角速度和最小周期为
$$
r_*=\sqrt{\frac{1/9}{4}}=\frac16,\qquad
\Omega=3-\frac4{36}=\frac{26}{9},\qquad
T=\frac{2\pi}{26/9}=\frac{9\pi}{13}.
$$

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 把从新截面起算的转角记作 $s=\theta-\varphi$。角度方程的解为
$$
\rho(\varphi+s)=uG_\varphi(s),\qquad
G_\varphi(s)=\exp\bigl(\sin(\varphi+s)-\sin\varphi-s/2\bigr).
$$
在 $0\le s\le2\pi$ 上有 $G_\varphi(s)\le e^2$，故例如 $|u|<1/(4e^2)$ 时，这段解一直在环带内。首次返回时 $s=2\pi$，所以
$$
P_\varphi(u)=uG_\varphi(2\pi)=e^{-\pi}u.
$$
按式 (4.2) 把角度换回时间，得到
$$
T_\varphi(u)=\int_0^{2\pi}\frac{ds}{1+uG_\varphi(s)}.
$$
由于 $T_\varphi(0)=2\pi$，差商为
$$
\frac{T_\varphi(u)-T_\varphi(0)}{u}
=-\int_0^{2\pi}\frac{G_\varphi(s)}{1+uG_\varphi(s)}\,ds.
$$
$G_\varphi$ 有界，所以被积函数在 $u\to0$ 时一致趋于 $G_\varphi(s)$。因此
$$
T_\varphi'(0)=-\int_0^{2\pi}G_\varphi(s)\,ds<0,
$$
严格不等号来自 $G_\varphi(s)>0$。换射线没有改变本例的一圈偏差倍率，但这不意味着邻近轨线都用同一时间返回。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 在截面上 $\theta=0$，$\rho=u$，故对 $0<|u|<1/2$，由式 (4.2) 有
$$
\left.\frac{d|\rho|}{dt}\right|_{t=0}
=(1+u)|u|(-2/3+u)<0.
$$
因此出发后的一小段时间里，距离确实在缩小。但沿整个圆的径向线性系数为
$$
F_\rho(0,\theta)=\tfrac13-\cos\theta.
$$
这个 $F$ 光滑、关于 $\theta$ 为 $2\pi$ 周期，且 $F(0,\theta)=0$，所以命题 4.4 适用，给出 $m=\exp(2\pi/3)>1$。再由命题 4.6，圆轨道不稳定。起点的系数是负的，一圈积分却是正的；二者回答的是不同的问题。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 负号场有 $F_\rho(0,\theta)=0$，也有 $F_\theta(0,\theta)=0$。把式 (4.2) 的原时间方程沿圆轨道线性化，得到 $\dot v=0$、$\dot w=v$。因此 $v(t)=v(0)$，$w(t)=w(0)+tv(0)$。经过时间 $2\pi$ 的线性变分矩阵是
$$
\begin{pmatrix}
1&0\\
2\pi&1
\end{pmatrix}.
$$
它的两个特征值都是 $1$，却不是单位矩阵：非零径向变分会带来角度变分。这个角度变化不直接贡献到圆的距离。至于径向变分在线性方程中保持不变，也不排除原方程中的三次项使真实的径向偏差缩小。例 4.7 正是用原方程证明了这种吸引性，并没有要求相位误差也趋于零。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 在角度方程中求导，得
$$
\frac{dv}{d\theta}
=e^{-\sin\theta}\left(\frac{d\rho}{d\theta}-\cos\theta\,\rho\right)
=e^{\sin\theta}v^2.
$$
设 $v_0=e^{-\sin\theta_0}u$。当 $v_0\ne0$ 时，积分 $(1/v)'=-e^{\sin\theta}$ 得到
$$
v(\theta)=
\frac{v_0}{1-v_0\int_{\theta_0}^{\theta}e^{\sin s}\,ds}.
$$
当 $v_0=0$ 时，解恒为零。令 $B=\int_0^{2\pi}e^{\sin s}\,ds>0$。从 $\Sigma$ 出发有 $v_0=u$，返回时也有 $v=\rho$，故
$$
P(u)=\frac{u}{1-Bu}
$$
对足够小的 $u$ 成立。这里一圈返回的存在性由命题 4.4 保证，因为本题的 $F$ 满足其中的光滑性、周期性及零偏差条件。

从任意角度的内侧出发时，$v_0<0$，分母随角度增加且不小于 $1$。于是 $|\rho|\le e|v_0|\le e^2|u|$。取 $|u|<1/(4e^2)$，解便留在 $|\rho|<1/4$ 内，可以一直走下去，且 $\theta$ 趋于无穷。由于 $e^{\sin s}\ge e^{-1}$，分母趋于无穷，故 $v\to0$，进而 $\rho\to0$。

在外侧，取固定 $\eta>0$，足够小，使得 $0<u<\eta$ 时返回公式适用且 $1-Bu>0$。从截面上任意 $0<u_0<\eta$ 出发，只要各次返回仍在这个区间，就有 $1/u_{n+1}=1/u_n-B$。若一直不离开，便有 $1/u_n=1/u_0-nB$ 对所有 $n$ 成立，右侧最终不再为正，与 $u_n>0$ 矛盾。所以某次返回的距离至少为 $\eta$。由定义 4.5，$\Gamma$ 不轨道稳定，尽管它从内侧吸引足够近的轨线。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 由例 4.7，负号场的轨线一直留在环带内，非零偏差保持符号，并满足
$$
|\rho(\theta)|^{-2}=|u_0|^{-2}+2H_0(\theta).
$$
第 $n$ 次返回在 $\theta=2\pi n$，而 $H_0(2\pi n)=2\pi n$，所以
$$
|u_n|^{-2}=|u_0|^{-2}+4\pi n,\qquad
\lim_{n\to\infty}\sqrt n\,|u_n|=\frac{1}{\sqrt{4\pi}}.
$$
要按时间计算，不能把第 $n$ 次返回直接当作时刻 $2\pi n$。由例 4.7，$\rho(t)\to0$，而式 (4.2) 给出
$$
\frac{\theta(t)}{t}=1+\frac1t\int_0^t\rho(s)\,ds\longrightarrow 1.
$$
这里平均值趋于零：给定任意正的误差界，先取一个固定时刻，使之后的 $|\rho|$ 小于这个界；此前有限一段的积分除以 $t$ 后趋于零。再用 $2H_0(\theta)=2\theta+1-\cos\theta$，得到
$$
\frac{|\rho(t)|^{-2}}{t}
=\frac{|u_0|^{-2}+2\theta(t)+1-\cos\theta(t)}{t}
\longrightarrow 2.
$$
因 $\operatorname{dist}(z(t),\Gamma)=|\rho(t)|$，第二个极限是 $1/\sqrt{2}$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** $F(0,0)=0$，且
$$
F_x=\lambda+2x,\qquad F_\lambda=1+x,\qquad F_{xx}=2.
$$
在原点，三个偏导依次为 $0,1,2$，所以由定义 5.1，原点是简单折叠点。命题 5.2 中的 $\gamma=-2$，因此充分靠近原点时，$\lambda>0$ 无解，$\lambda=0$ 有一解，$\lambda<0$ 有两解，分别在 $x<0$ 和 $x>0$。

在 $|x|<1/2$ 内可以直接解出
$$
\lambda=g(x)=-\frac{x^2}{1+x},\qquad
g'(x)=-\frac{x(2+x)}{(1+x)^2}.
$$
当 $\lambda\uparrow0$ 时，两支解均趋于原点，因为 $x^2=-(1+x)\lambda\le \tfrac32|\lambda|$。在两支上 $g'(x)\ne0$，故 $dx/d\lambda=1/g'(x)$。负 $x$ 支的 $g'(x)$ 从正值趋于零，所以 $dx/d\lambda\to+\infty$；正 $x$ 支的 $g'(x)$ 从负值趋于零，所以 $dx/d\lambda\to-\infty$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 原点满足 $F=F_x=0$，且 $F_\lambda=1$、$F_{xx}=2$，所以是简单折叠点，给定的 $t_0$ 也是该点的单位切向量。按第一章定义 1.5，预测点是 $(h,0)$，且
$$
G_h(x,\lambda)=
\begin{pmatrix}
x^2+\lambda+\lambda^2\\
x-h
\end{pmatrix}.
$$
在预测点，$G_h(h,0)=(h^2,0)$，雅可比的两行分别为 $(2h,1)$ 和 $(1,0)$。因此式（5.3）给出 $\Delta x=0$、$2h\Delta x+\Delta\lambda=-h^2$。一步之后，
$$
P^{(1)}=(h,-h^2),\qquad G_h(P^{(1)})=(h^4,0).
$$
准确校正点必须满足 $x=h$ 及 $\lambda^2+\lambda+h^2=0$。因为 $0<h<1/2$，判别式 $1-4h^2$ 为正。两根中，只有取正平方根的那一根在 $h\downarrow0$ 时趋于零，故所求点为
$$
\left(h,\frac{-1+\sqrt{1-4h^2}}{2}\right).
$$
另一根趋于 $-1$，不在基点附近。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 抛物线 $\lambda=x^2$ 在 $x=-s$ 处的切向量可取 $(1,-2s)$，所以
$$
t_0=\frac{(1,-2s)}{\sqrt{1+4s^2}}.
$$
按式（5.1），原点落在校正直线上，当且仅当
$$
h=t_0\cdot\bigl((0,0)-P_0\bigr)
=\frac{s+2s^3}{\sqrt{1+4s^2}}>0.
$$
在原点 $F_x=0$、$F_\lambda=-1$，由式（5.2），
$$
\det DG_h(0,0)=\frac{1}{\sqrt{1+4s^2}}\ne0.
$$
将所求 $h$ 代入第二行，直线方程化为 $x-2s\lambda=0$。再代入 $\lambda=x^2$，得到 $x(1-2sx)=0$。故全部交点为
$$
(0,0),\qquad \left(\frac1{2s},\frac1{4s^2}\right).
$$
折点处的雅可比可逆，并不排除同一条直线在别处还与曲线相交。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 在原点，$F=F_x=0$、$F_\lambda=-1$，但 $F_{xx}=0$，所以不是定义 5.1 的简单折叠点。直接解 $x^4=\lambda$：$\lambda>0$ 时两解是 $\pm\lambda^{1/4}$，两点随 $\lambda\downarrow0$ 都趋于原点；$\lambda=0$ 时一解；$\lambda<0$ 时无实解。因此它确有折返，而例 5.5 的 $x^3=\lambda$ 始终只有一支。两个例子的二阶导数都为零，可见不满足简单折叠的二阶条件时，不能只凭这个二阶条件决定曲线是否折返。

把原点的偏导代入式（5.2），矩阵为 $\begin{pmatrix}0&-1\\a&b\end{pmatrix}$，行列式为 $a$。所求方向即所有满足 $a^2+b^2=1$ 且 $a\ne0$ 的方向，与例 5.5 的同一行列式判据相符。

</div>

## 第六章

[返回第六章正文](06_simple_kernel_branch_switching.md)

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 有
$$
A=\begin{pmatrix}0&2\\0&1\end{pmatrix},\qquad k=(1,0),\qquad
\ell(v_1,v_2)=v_1-2v_2 .
$$
它的值域由 $(2,1)$ 张成，故 $\ell A=0$，并且 $\ell(k)=1$。取 $b=(1,0)$，输出投影条件等价于第二个方程等于零，得到 $y=x^2$。约化式
$$
g(x,\lambda)=\ell F(x,x^2,\lambda)=2\lambda x-x^2
$$
给出 $\beta=2,\ \gamma=-1$，于是 $\Lambda'(0)=1/2$，精确非零支为 $(x,y,\lambda)=(s,s^2,s/2)$；另外还有 $x=y=0$ 的零支。只读第一行的二阶项会得到 $-3$ 而不是 $-1$，因为它没有消去其他输出方向。等价地，横向状态补入 $y=x^2$ 后，第一行出现了额外的 $2x^2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 二者在原点的状态导数都是零，状态空间只有一维，因此核为整个状态轴，确实是简单核。取 $k=1$、$\ell=1$，混合导数在原点都为零，故 $\beta=0$。对 $F_+$，$\lambda^2+x^2$ 只能在 $(0,0)$ 消失，故零点只有 $x=0$。对 $F_-$，零点则是 $x=0$ 与 $x=\lambda$、$x=-\lambda$。有限维隐函数定理用于除去平凡因子后的方程时，需要其对参数的导数不为零；这里这个条件失败，两个同核维数的例子便给出互不相同的分岔图。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 代入 $x=u+\lambda$ 得到 $\widetilde F(u,\lambda)=u(u-2\lambda)$，所以 $\beta=-2,\gamma=1$。非零支为 $\lambda=u/2$，换回原状态就是 $x=3\lambda$。原式展开为 $F=x^2-4x\lambda+3\lambda^2$，于是 $F_{x\lambda}(0,0)=-4$。但新方程对参数求导时，要沿着状态基点 $x=\lambda$ 再移动一份：
$$
\widetilde F_{u\lambda}(0,0)=F_{x\lambda}(0,0)+F_{xx}(0,0)\frac{d}{d\lambda}(\lambda)=-4+2=-2 .
$$
在原式坐标中 $x=0$ 并不是那条已知支，直接在这个坐标上套用零支的混合导数公式会少掉第二项。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 有
$$
A=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
\ker A=\operatorname{span}\{(1,0)\}=\operatorname{ran}A .
$$
所以任何在值域上为零的 $\ell$ 都满足 $\ell(k)=0$。可取 $\alpha$ 读第一个状态坐标、$\ell$ 读第二个输出坐标、$b=(0,1)$。这时 $E$ 为第二坐标轴，$\beta=1,\gamma=-1$。令 $x=s,y=sz$，把 $z$ 写成第二坐标标量，切换方程为 $(z,\lambda-s)=0$，在 $s=0$ 处对 $(z,\lambda)$ 的导数就是 $2\times2$ 单位矩阵。非零支是 $(x,y,\lambda)=(s,0,s)$。这个例子之所以能切换，是因为两个校正方向补完了值域；零特征值代数上不单重并不妨碍这份几何论证，但后来讨论小特征值的动态符号时会有影响。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 在基点 $(z,\lambda;s)=(0,0;0)$，由 (6.5) 对 $s$ 求偏导，得到 $\partial_s\widehat F=\frac12D_u^2F(0,0)[k,k]$，其中 $\frac12$ 来自 $\int_0^1\theta\,d\theta$。所以支上的全导数满足
$$
A z'(0)+\lambda'(0)D_{u\lambda}F(0,0)[k]
+\tfrac12D_u^2F(0,0)[k,k]=0.
$$
先用 $\ell$ 得到 $\lambda'(0)=-\gamma/\beta$，再用 $P$ 并反解 $A|_E$ 得到 $z'(0)$。

在所给例中，$A=\begin{pmatrix}0&1\\0&3\end{pmatrix}$，取 $\ell(v_1,v_2)=v_1-v_2/3$，则混合导数向量为 $(1,-1)$，二阶偏导的一半为 $(-3,1)$，故 $\beta=4/3,\gamma=-10/3$，所以 $\lambda'(0)=5/2$。代回全导数方程得到第二状态方向的 $z'(0)=1/2$。直接令 $x=s,y=sz$ 且除去 $s$ 后得 $\lambda-3s+z=0,\ 3z+s-\lambda=0$，解为 $\lambda=5s/2,\ z=s/2$，即 $y=s^2/2$，与方向计算一致。

</div>

## 第七章

[返回第七章正文](07_reflection_symmetry_and_pitchfork.md)

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** $A=\operatorname{diag}(0,-2,-1)$，$k=(1,0,0)$，可取 $\alpha$、$\ell$ 读各自的第一分量，故 $\beta=1$。横向方程给 $y=x^2/2,\ z=2x^2$，所以 $w_2=(0,1/2,2)$。第一行直接代入得到
$$
g(x,\lambda)=x(\lambda+(1/2-4-3)x^2)=x(\lambda-\tfrac{13}{2}x^2),
$$
即直接三次项 $-3$ 与两项反馈 $1/2,-4$ 合成 $\kappa=-13/2$。定理 7.2 给出非零支在 $\lambda>0$，振幅 $x=\pm\sqrt{2\lambda/13}$。原点线性化的零特征值代数单重，两个横向特征值严格为负，满足命题 7.3 假设。因此小的正参数时零支不稳定，两条非零支局部渐近稳定；小的负参数时只有稳定的零支。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 解第二行给 $y=x^2$。第一行的零点是 $x=0$ 以及 $\lambda<0$ 时的 $x=\pm\sqrt{-2\lambda}$，故 $\Lambda(s)=-s^2/2$。雅可比是下三角矩阵，对角元为 $-2\lambda-3x^2$ 和 $-3$。在零支，第一特征值 $-2\lambda$ 表明 $\lambda<0$ 时不稳定、$\lambda>0$ 时局部渐近稳定；在非零支，它为 $4\lambda<0$，所以两条非零支均局部渐近稳定。这里 $\beta=-2,\kappa=-1$，非零支位于 $\beta\lambda>0$ 的一侧，也就是零支已经不稳定的一侧，因此仍是超临界。左右用原参数的正负标记时，会因参数方向反转而换位。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 零核和反射条件都满足，横向方程仍给 $y=x^2$，但是 $g=x(\lambda-x^4)$，故 $\beta=1,\kappa=0$。这使定理 7.2 要求非零的三次系数失效。非零解在 $\lambda>0$，为 $x=\pm\lambda^{1/4},\ y=\sqrt{\lambda}$；$\lambda\le0$ 时没有非零解。在非零解处，雅可比下三角，两个对角元是 $\lambda-5x^4=-4\lambda$ 和 $-1$，故两支都局部渐近稳定。这里平衡了除去平凡支后的 $\lambda$ 与 $x^4$，而不是通常的 $\lambda$ 与 $x^2$，所以振幅是四次方根尺度。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 平衡要求 $y=0$、$x(\lambda-x^2)=0$。非零支只在 $\lambda>0$，为 $(\pm\sqrt\lambda,0)$。其雅可比
$$
\begin{pmatrix}0&1\\-2\lambda&0\end{pmatrix}
$$
有特征值 $\pm\mathrm i\sqrt{2\lambda}$。令 $H=y^2/2-\lambda x^2/2+x^4/4$，沿任何解有
$$
\dot H=y(\lambda x-x^3)+(-\lambda x+x^3)y=0.
$$
给平衡点增加任意小的非零 $y$ 偏差后，能量比平衡点的能量严格大；若这条轨道趋于该平衡点，能量连续性将迫使能量差趋于零，与守恒矛盾。因此它不是局部渐近稳定。临界线性化 $A=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ 的核虽是一维，但零特征值的代数重数为二，违反命题 7.3 的单根假设。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 第二个方程给 $y=x^2$，非零支为
$$
(x,y,\lambda)=(s,s^2,s^2-\delta s).
$$
其在原点的参数斜率为 $-\delta\ne0$，所以固定 $\delta$ 后足够小的邻域内，每个非零小参数有一个非零解；另一支是零支。雅可比下三角，横向特征值为 $-1$，第一特征值在零支为 $\lambda$，在非零支为 $s(\delta-2s)$。当 $0<|s|<|\delta|/2$ 时，后者的符号与 $\delta s$ 相同，而 $\lambda=s(s-\delta)$ 的符号与 $\delta s$ 相反。因此小负参数时零支稳定、非零支不稳定；小正参数时非零支稳定、零支不稳定。

非零支上的 $\lambda(s)$ 在 $s=\delta/2$ 处有严格极小值 $-\delta^2/4$。这个点 $s\ne0$，所以不是零支上的点；其状态坐标为 $(\delta/2,\delta^2/4)$。在约化方程 $g=x(\lambda+\delta x-x^2)$ 上，这里 $g_x=0$，$g_\lambda=\delta/2\ne0$、$g_{xx}=-\delta\ne0$，正是第五章的简单折叠条件。破坏反射把原来的对称分支变成了跨临界交叉及另一处分支折返，而没有删去零支。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 沿 $r=1$ 转一圈的周期是 $T=2\pi/\omega$。半径偏差一圈乘 $e^{-\kappa T}$，角度初始偏差原样保留，所以在 $(r,\vartheta)$ 的局部坐标中
$$
M=\operatorname{diag}(e^{-\kappa T},1),\qquad a=(0,\omega)^{\mathsf T}.
$$
对 $\vartheta=0$，$c=(0,1)^{\mathsf T}$，故 $c^{\mathsf T}a=\omega\ne0$；$1$ 代数单重，边接矩阵可逆，其行列式为 $\omega(1-e^{-\kappa T})>0$。若取 $r=1$，则 $c=(1,0)^{\mathsf T}$，$c^{\mathsf T}a=0$，整条原圆轨道都待在这个所谓的截面里，不能固定时间起点。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 在 $r=1$，角速度为 $1$、周期 $T=2\pi$。固定运行时间 $T$ 后，角度偏差成为初角偏差加 $T$ 倍的半径偏差，半径偏差不变。因此
$$
M=\begin{pmatrix}1&T\\0&1\end{pmatrix},\qquad a=(1,0)^{\mathsf T}.
$$
取相位 $\vartheta=0$，即 $c=(1,0)^{\mathsf T}$，确有 $c^{\mathsf T}a=1$。但令 $h=(0,1/T)^{\mathsf T}$、$\tau=-1$，便有 $(M-I)h+a\tau=0$ 与 $c^{\mathsf T}h=0$。尽管 $M-I$ 的核仅一维，$a$ 也在它的像内；广义特征方向能用缩短周期抵消。这里附近每个固定半径本来就有自己的周期，定好相位仍不能将这一整族压成一个局部唯一解。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 三个分量方程依次是 $2\tau=4$、$-h_2/2=1$、$-3h_3/4=-3/4$，故 $\tau=2,h_2=-2,h_3=1$。相位方程 $3h_1+h_2+h_3=0$ 使 $h_1=1/3$。在截面上以 $(u,v)$ 表示后两坐标，第一坐标为 $-(u+v)/3$。式 (8.4) 的投回只沿 $a$ 方向改第一坐标，后两坐标由 $M$ 作用后为 $(u/2,v/4)$，故回归导数在所选截面坐标中是 $\operatorname{diag}(1/2,1/4)$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 写 $\Omega=\omega_0+\lambda>0$。仍用 $(r,\vartheta)$ 坐标，则 $a=(0,\Omega)^{\mathsf T}$，沿轨道变分矩阵 $U(t)=\operatorname{diag}(e^{-\kappa t},1)$。满足式 (8.3) 的 $w=(0,1/\Omega)^{\mathsf T}$，所以 $p(t)=w$。参数导数 $f_\lambda=(0,1)^{\mathsf T}$，积分给
$$
T'=-\int_0^T \Omega^{-1}dt=-T/\Omega=-2\pi/\Omega^2 .
$$
直接对 $T=2\pi/\Omega$ 求导，得到同一个负值，符合速度增大时一圈变短。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 若旧流为 $\Phi_0^t(x)$，则 $\Phi_0^{(1+\lambda)t}(x)$ 对 $t$ 的导数恰是 $(1+\lambda)f_0$ 在当前点的值，且起点不变。由初值唯一性，这是新流，所以轨道集合不变，周期为 $T_*/(1+\lambda)$。用伴随公式时，在 $\lambda=0$ 有 $f_\lambda=f_0$，而 $p(t)^{\mathsf T}f_0(\gamma(t))=1$，故 $T'(0)=-\int_0^{T_*}1\,dt=-T_*$。两种计算相同，不必求初点对参数的变化。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 按正向次序
$$
M=A_2A_1A_0=\begin{pmatrix}1&1/3\\0&1/3\end{pmatrix},\qquad
A_2A_1r_0+A_2r_1+r_2=\binom{2/3}{5/6}.
$$
由相位得 $(h_0)_1=0$，消元式的第二行给 $-(2/3)(h_0)_2=5/6$，得 $(h_0)_2=-5/4$。第一行为 $(h_0)_2/3+\tau=2/3$，得 $\tau=13/12$。用 $\alpha_i=1/3$ 逐段递推，
$$
h_1=\binom{-8/9}{-7/2},\qquad h_2=\binom{-55/36}{-7/6},\qquad
h_3=A_2h_2+(13/36)e_1-r_2=\binom{0}{-5/4}.
$$
最后回到 $h_0$，所以该解满足全部段式，而不只是合成后的首尾式。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 周期 $T=2\pi/\omega$；经过一段时长 $d$，角度偏差不变，半径偏差乘 $e^{\kappa d}$。故单圈矩阵是 $\operatorname{diag}(1,e^{\kappa T})$，其欧氏算子范数是 $e^{\kappa T}$，逆的算子范数是 $1$，条件数为 $e^{\kappa T}$。等分时单段相应两个数都改成 $e^{\kappa T/m}$。但把 $m$ 段的径向乘子相乘，仍得 $e^{\kappa T}$，所以每次单独的传播虽然更短，原轨道每圈的横向不稳定并未改变。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 缩放后，各段残差的和仍为零。对段方程相加，所有 $h_i-h_{i+1}$ 抵消，且 $\sum_i\alpha_i=1$，所以仍有 $\tau=0$。从 $h_0=0$ 出发，每步以 $h_{i+1}=h_i-r_i$ 更新，前半每步减 $1/m$，后半每步加 $1/m$。因此最大绝对改动为 $(m/2)(1/m)=1/2$，不随 $m$ 减小。这里端点局部误差是 $O(1/m)$，但积累了 $m/2$ 步；用原始段最大残差作右端范数时，不能声称全系统逆的范数有与 $m$ 无关的上界。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 取
$$
h_0=v-\frac{c^{\mathsf T}v}{c^{\mathsf T}f_0}f_0,\qquad \tau=-1.
$$
因为 $(M-I)f_0=0$，有 $(M-I)h_0=f_0$，同时 $c^{\mathsf T}h_0=0$。按零右端的式 (9.2) 递推，即 $h_{i+1}=A_i h_i+\alpha_i f_{i+1}\tau$。式 (9.3) 的消元计算给 $h_m=Mh_0+f_0\tau=h_0$，从而全系统有非零齐次解（至少 $\tau\ne0$）。换任何分段仍有 $\sum_i\alpha_i=1$，周期列仍然合成 $f_0$，不能消除这个广义特征方向。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 固定段首状态和段时长 $\alpha_iT$，由流的时间重标关系 $\Phi_\lambda^{\alpha_iT}(x_i)=\Phi_0^{(1+\lambda)\alpha_iT}(x_i)$，取 $\lambda=0$ 的导数得 $v_i=\alpha_iT f_{i+1}$。再用 $L_{m:i+1}f_{i+1}=f_0$，所以
$$
T'=-\sum_i w^{\mathsf T}L_{m:i+1}v_i
=-T\sum_i\alpha_i\, w^{\mathsf T}f_0=-T.
$$
只用到了各段比例之和为 $1$，答案不依赖具体怎样分段。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 不动点条件为 $\mu+2u^2=0$。在 $\mu<0$ 处有 $u_\pm=\pm\sqrt{-\mu/2}$，在 $\mu>0$ 处无实根。乘子 $P_\mu'(u_\pm)=1+4u_\pm$；当负参数充分接近零，负支的乘子在 $(-1,1)$ 内，故吸引，正支乘子超过 $1$，故排斥。折点 $(0,0)$ 的乘子是 $1$，不能用严格收缩条件给它分类。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 角速度常数使两条圆轨道的周期都为 $T=2\pi/\omega$，径向平衡仍是 $u_\pm=\pm\sqrt{-\mu}$。径向线性变分率为 $2u_\pm$，所以一圈乘子 $e^{2T u_\pm}$。在参考位置 $u=0,\mu=0$，对参数求变分得 $\dot z=1,z(0)=0$，故返回偏差对参数的导数为 $T$。对 $\mu=0$ 用 $P_0(u)=u/(1-Tu)=u+Tu^2+O(u^3)$，得 $R_{uu}(0,0)=2T$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 这里 $R(u,\mu)=\mu u+u^2=u(\mu+u)$，所以 $R_\mu(0,0)=0$，缺失参数非退化性。两支是 $u=0$ 和 $u=-\mu$，在原点相交，且对原点两侧的非零参数都有两支；并没有「经过参数后两根同时消失」。乘子分别为 $1+\mu$ 和 $1-\mu$，小参数过零时交换吸引与排斥。仅知乘子等于 $1$ 和 $R_{uu}\ne0$ 并不足以判定折叠。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 新映射为 $Q_\mu(v)=h(P_\mu(h^{-1}(v)))$，剩余为 $S(v,\mu)=Q_\mu(v)-v$。在原点，$S_\mu=c R_\mu$。为看二阶状态导数，先写成 $S(h(u),\mu)=h(u+R(u,\mu))-h(u)$。在 $\mu=0$ 附近，$R(u,0)=b u^2+o(u^2)$，故 $S(h(u),0)=cb u^2+o(u^2)$。因 $u=v/c+o(v)$，得到 $S_{vv}(0,0)=R_{uu}(0,0)/c$。两项保持非零；新比值 $-S_{vv}/(2S_\mu)$ 是原比值乘 $c^{-2}$，所以折叠在参数的同一侧，坐标翻转只是交换左右臂。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** $R_\mu(0,0)=1,R_{uu}(0,0)=2,R_{u\mu}(0,0)=1$，增广系统 $(R,R_u)=0$ 的 Jacobian 为
$$
\begin{pmatrix}0&1\\2&1\end{pmatrix},
$$
行列式 $-2$。在校正条件 $u=s$ 下，$R=s^2+\mu(1+s)=0$，所以 $(u,\mu)=(s,-s^2/(1+s))$。$|s|<1$ 时公式光滑，过零时 $u$ 仍能连续地从负变正，虽 $\mu$ 的一阶导数恰为零且参数方向反转。这是固定参数不宜过折点、而可沿 $u$ 继续的直接例子。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 令 $F(x,\mu)=P_\mu(x)-x$。$F(0,0)=0$ 且 $F_x(0,0)=-2\ne0$，隐函数定理给局部唯一光滑固定支 $x_*(\mu)$。从 $F(x_*(\mu),\mu)=0$ 求导得 $-2x_*'(0)+d=0$，所以 $x_*'(0)=d/2$。以偏差 $u=x-x_*(\mu)$ 作坐标，新映射 $u\mapsto P_\mu(u+x_*(\mu))-x_*(\mu)$ 的零点对每个 $\mu$ 都为固定点。其乘子沿原固定支读取。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** $a(\mu)=-(1+\mu)$，所以 $\alpha=-1$；二次系数为零，三次为 $-1$，故 $\chi=-1$。条件 $-\alpha\mu/\chi>0$ 就是 $\mu<0$。令 $x=\sqrt{-\mu}$，则 $P_\mu(x)=-(1+\mu)x-x(-\mu)=-x$，奇对称性给另一步返回。两点处单步导数为 $-1-\mu-3(-\mu)=-1+2\mu$，故两步乘子 $(-1+2\mu)^2>1$，真两周期排斥。另一方面，对充分小的负 $\mu$，零点乘子 $-1-\mu$ 在 $(-1,1)$，所以该固定点吸引。这正是排斥的两周期出现在原固定支仍吸引的一侧。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 在 $x_*(r)=(r-1)/r$ 附近令 $u=x-x_*(r)$。代入并减去固定值后精确得到
$$
\widetilde P_\mu(u)=(2-r)u-r u^2=(-1-\mu)u-(3+\mu)u^2.
$$
所以 $\alpha=-1,b=-3,c=0,\chi=9$。定理 11.1 给出新的真两周期在 $\mu>0$ 一侧，且因 $\chi>0$ 是吸引的。两点离各自参数处原固定点的有符号偏差分别为 $\pm\sqrt\mu/3+o(\sqrt\mu)$，这里距离的参考点是 $x_*(3+\mu)$，不是固定的 $x_*(3)$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 在零参数，
$$
d^{-1}P_0(dy)=-y+(bd)y^2+(cd^2)y^3+O(y^4).
$$
故 $\widetilde b=bd,\widetilde c=cd^2,\widetilde\chi=d^2(b^2+c)=d^2\chi$。固定支乘子仍是 $a(\mu)$，因此 $\widetilde\alpha=\alpha$。由于 $d^2>0$，$-\alpha\mu/\widetilde\chi$ 和原来同号；$d<0$ 只是交换两个周期点的正负坐标，不改变出现一侧和吸引或排斥。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 假设 $x,y$ 是区间内不同的两点且互相返回。不妨 $x<y$。递增性（即使只要求非减）就给 $P_\mu(x)\le P_\mu(y)$，于是 $y\le x$，矛盾。对平面自治周期轨道，第十章得出其局部标量返回的导数为正，因此在该点的足够小邻域返回图保持递增。这样的标量截面不可能在近邻产生本章的翻转，入手应怀疑离散模型、时变模型或高维有效截面的区别，而不是仅据采样中一次乘子估计的负号作结论。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $b=0$ 时根是 $-\sqrt3,0,\sqrt3$，都是简单根；$G_x=3x^2-3$ 在两端根为六、在零为负三，所以两端不稳定而中间稳定。$b=2$ 时 $G=(x-1)^2(x+2)$，实根有两个，$1$ 二重、$-2$ 简单。$b=3$ 时极值位置是 $\pm1$，函数值为五与一，都为正；只有最左的递增支穿零，实根唯一且简单。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $f_{uu}=6u+2a$，所以中心是 $u=-a/3$，取 $u=x-a/3$。展开后
$$
f=x^3+(a-a^2/3)x+b-a^2/3+2a^3/27.
$$
新的一次系数为 $a-a^2/3$，新常数为 $b-a^2/3+2a^3/27$。它们按这个次序对 $(a,b)$ 的 Jacobian 在原点是单位阵，因而局部可逆。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 在原点 $f_a=0,f_b=1$，$f_{ua}=0,f_{ub}=0$，故参数矩阵第二行全零。对任意实参数，$f_u=3u^2+a^2\ge0$；若 $a\ne0$ 则严格正，若 $a=0$ 仍是严格递增的立方加常数，只有在零处斜率为零。且函数从负无穷到正无穷，所以总有且只有一个不同的实根，不会出现三个。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 列按 $u,a,b$，矩阵为
$$
\begin{pmatrix}0&2&1\\0&1&2\\6&0&0\end{pmatrix},
$$
行列式为 $6(4-1)=18$。修正使此矩阵乘 $(\Delta u,\Delta a,\Delta b)^\top$ 等于 $-(r_1,r_2,r_3)^\top$。第三行得 $\Delta u=-r_3/6$；解前两行的 $2\times2$ 系统，得 $\Delta a=(-2r_1+r_2)/3$、$\Delta b=(r_1-2r_2)/3$，所以三条残差能在一阶上分别纠偏。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 令 $x=\epsilon v$，方程除以 $\epsilon^3$ 后为 $v^3-v+\ell=0$。极大在 $-1/\sqrt3$，值为 $\ell+2/(3\sqrt3)$；极小在 $1/\sqrt3$，值为 $\ell-2/(3\sqrt3)$。恰在 $|\ell|<2/(3\sqrt3)$ 时二者异号，得到三个不同实根。固定 $a$ 对原式求导，得 $\partial x/\partial b=-1/(3x^2+a)=-\epsilon^{-2}/(3v^2-1)$，简单根时分母非零；接近折点时该量可以很大，这正是不能只靠反解参数来跟踪根的原因。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $P(s)=-2+3s-s^2=-(s-1)(s-2)$，两根为一、二，半径分别是 $1,\sqrt2$。角速度为三、四，周期 $2\pi/3,\pi/2$。径向指数 $2sP'(s)=2s(3-2s)$ 在两根分别为 $2,-4$，故乘子分别为 $e^{4\pi/3}$ 与 $e^{-2\pi}$。小圈排斥、大圈吸引。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** $s_f=\nu/(2c)=1$，半径一；$\mu=-\nu^2/(4c)=-2$。此时 $P=-2(s-1)^2$，所以所有足够靠近一、但不等于一的半径都向内变小。从半径略大于一开始，解单调下降且不能越过平衡半径，遂趋向一；从略小于一开始则继续减小，远离一。两侧行为不同，尽管在折叠点线性乘子为一。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 写 $\nu=-k$，$k>0$。正根满足 $\mu=ks+cs^2$，所以 $s\le\mu/k\to0$，且 $\mu/s=k+cs\to k$，故半径 $\sqrt s\sim\sqrt{\mu/k}$。若 $\nu=0$，平衡方程变成 $\mu=cs^2$，$s=(\mu/c)^{1/2}$，半径则为 $(\mu/c)^{1/4}$。在后者，通常主导的 $s$ 项已为零，所以平衡需由 $s^2$ 项承担。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** $P_s=\nu-2cs+3\gamma s^2=0$ 给 $\nu=2cs-3\gamma s^2$，代回 $P=0$ 给 $\mu=-cs^2+2\gamma s^3$。从第一式反解
$$
s=\frac{\nu}{2c}+\frac{3\gamma\nu^2}{8c^3}+O(\nu^3).
$$
代入第二式，$-cs^2$ 贡献 $-\nu^2/(4c)-3\gamma\nu^3/(8c^3)$，而 $2\gamma s^3$ 贡献 $\gamma\nu^3/(4c^3)$，二者相加得到
$$
\mu_f(\nu)=-\frac{\nu^2}{4c}-\frac{\gamma\nu^3}{8c^3}+O(\nu^4).
$$
更高项不改折叠的二次主项，却改了下一阶位置。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 在折叠处 $P=P_s=0$，$(P,P_s)$ 的 Jacobian 对 $(s,\mu)$ 为 $\begin{pmatrix}0&1\\-2c&0\end{pmatrix}$，行列式 $2c$。另一方面 $G_r=P+2r^2P_s$，$G_{rr}=6rP_s+4r^3P_{ss}$，所以折叠时另一个 Jacobian 为
$$
\begin{pmatrix}0&r_*\\ -8cr_*^3&1\end{pmatrix}.
$$
行列式是 $8c r_*^4=2\nu^2/c$，随 $\nu\downarrow0$ 消失，而第一个行列式一直是 $2c$。这具体展示了半径方程里小因子造成的局部尺度问题。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 近零处 $1+\mu-2u>0$，圆周方程就是 $1+\mu-2u=1$，故 $u=1/100$、$r_*=1/10$。径向乘子为 $1-4u=24/25$，所以径向吸引。复倍率的额外辐角为零，圆上一步转 $\omega$。原点线性倍率 $1+\mu=51/50>1$，在小邻域排斥。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 正分支给 $u=-\mu/2=3/200$、$r_*=\sqrt{3/200}$；径向乘子 $1+4u=53/50>1$，所以小圆排斥。原点线性倍率为 $97/100<1$，故吸引。这是亚临界情形，两者的法向稳定性相反。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 近零有 $u=-\mu/a+O(\mu^2)$，且倍率的实部 $1+\mu+au=1+O(\mu^2)$，虚部 $bu=-b\mu/a+O(\mu^2)$。附近辐角取连续实值，则转角是 $\omega-b\mu/a+O(\mu^2)$。若 $b\ne0$，转角在零附近有非零导数，因而每个足够小的单边分支区间里，其值都扫过一段非平凡角区间；有理和无理的整圈比例都稠密，不能保证所有非零参数都无理。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 坐标轴的 $\cos4\theta=1$，半径为 $r_{\rm ax}=\sqrt{\mu/(a-b)}$，可取初点 $z_0=r_{\rm ax}$。对角线的 $\cos4\theta=-1$，半径为 $r_{\rm dg}=\sqrt{\mu/(a+b)}$，可取初点 $z_0=e^{i\pi/4}r_{\rm dg}$。乘 $i$ 后仍保持原类别及同一半径，因此每条轨道依次为 $z_0,iz_0,-z_0,-iz_0,z_0$，周期四。半径不同，所以二者共享不了任何点，不是同一条轨道。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 圆周条件为 $(1+\mu)^2+b^2 u^2=1$。对小的非零 $\mu$，正解只在 $\mu<0$ 有，
$$
u=\frac{\sqrt{-2\mu-\mu^2}}{|b|},\qquad
r=\frac{(-2\mu-\mu^2)^{1/4}}{\sqrt{|b|}} .
$$
半径是 $|\mu|^{1/4}$ 阶，不再是 $|\mu|^{1/2}$。径向乘子 $1+2b^2u^2>1$，故排斥。这是退化模型中下一阶径向作用改变标度的一个特例。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 每一步的净增量 $F(F^j(x))-F^j(x)$ 都在 $[a,b]$ 内，故 $na\le F^n(x)-x\le nb$。除以 $n$，再取极限即可。对刚性提升 $F(x)=x+\alpha$，第 $n$ 步净位移恰为 $n\alpha$，所以 $\rho=\alpha$，圆上取其模一。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** $H G^n(x)=F^n H(x)$。利用 $\sup_y|H(y)-y|<\infty$，得
$$
\big|(G^n(x)-x)-(F^n H(x)-H(x))\big|\le 2\sup_y|H(y)-y|.
$$
除以 $n$ 后右端趋零，两个极限分别是 $\rho(G),\rho(F)$。这里比较的是固定的提升；若再把某个提升改一个整数，真实值会相应偏移，但模一仍相同。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 固定点满足 $\sin(2\pi x)=0$，故两个类是 $x=0,1/2$。导数在两点分别为 $1-K=2/5$、$1+K=8/5$；前点吸引，后点排斥。吸引点一侧的足够近但不相等的点只能趋向它，不会在有限步里变成固定点（映射可逆），也不可能形成周期轨道后仍趋向这个不同的点。因此旋转数为零只保证存在固定点，并不让所有点固定或周期。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 边界时 $\sin(2\pi x)=1$，所以固定类为 $x=1/4$，导数 $1-K\cos(\pi/2)=1$。若 $\omega$ 再增大 $\delta>0$，则全线上
$$
F_{\omega,K}(x)-x-m
=\delta+\frac{K}{2\pi}(1-\sin(2\pi x))\ge\delta .
$$
沿迭代累积得 $\rho(F_{\omega,K})\ge m+\delta>m$。不仅没有固定类，而且平均每步走的圈数严格超过原锁频值。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 因角速度严格正，一圈所用时间为 $\int_0^{2\pi}d\theta/(\Delta-K\sin\theta)$。移相把正弦换成余弦，用 $t=\tan(\theta/2)$ 在两半圆分别换元，加起来得
$$
T=2\int_{-\infty}^{\infty}\frac{dt}{(\Delta-K)+(\Delta+K)t^2}
=\frac{2\pi}{\sqrt{\Delta^2-K^2}}.
$$
连续流的长期圈数除以时间为 $1/T$（最后不足一整圈只差一个有界量），所以每单位时间取样一次的提升具有旋转数 $\sqrt{\Delta^2-K^2}/(2\pi)$。这不是把离散模型的 $\omega$ 或 $K$ 代进去得到的结论。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 此时 $F(x)=x+(\omega+\varepsilon c)$，其旋转数恰为 $\omega+\varepsilon c$。所以 $W_\varepsilon(x)=p/q-\varepsilon c$ 与相位无关，锁频集合是一个点。这里常数平移描述了映射的全部效果，不是只看一阶近似，因此没有任何高阶宽度。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** $q=3$ 只保留整数频率 $0,\pm3,\pm6$ 一类项，所以 $A_q(x)=4+2\cos(6\pi x)-3\sin(12\pi x)$。取 $x=0$，值为 $6$；取 $x=1/6$，值为 $2$，因为两点的第二个正弦项都为零。故 $\max A_q-\min A_q\ge4$，即至少有这么大的宽度一次项。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 此时 $f(x+p/q)=f(x)$。设 $\omega=p/q-\varepsilon f(x)$，则第一步为 $x+p/q$，继而在每个 $x+jp/q$ 处取同样的 $f$ 值，归纳得第 $q$ 步为 $x+p$。根的唯一性说明这就是 $W_\varepsilon(x)$。只用到 $1/q$ 周期性，可以同时含有任意多个 $q$ 的整数倍谐波。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 对目标整数 $p$，方程是 $\cos(2\pi x)=(p-\omega)/\varepsilon$。在开区间 $|\omega-p|<\varepsilon$，令 $\theta=\arccos((p-\omega)/\varepsilon)\in(0,\pi)$，两相位为 $\theta/(2\pi)$ 与 $1-\theta/(2\pi)$。导数为 $1-2\pi\varepsilon\sin(2\pi x)$，第一点取 $(0,1)$ 中的值所以吸引，第二点大于 $1$ 所以排斥。上端点 $\omega=p+\varepsilon$ 给相位 $1/2$，导数为一，而 $F''(1/2)=4\pi^2\varepsilon>0$。故这里是非退化切触。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 半周期反对称给 $A_2=0$。像例 16.4 一样展开两步返回方程得到 $W_\varepsilon(x)=1/2+(\varepsilon^2/2)f(x)f'(x)+O(\varepsilon^3)$，余项因 $C^2$ 与相位紧而一致。取其极值，端点分别为 $1/2+(\varepsilon^2/2)\min(ff')+O(\varepsilon^3)$ 与 $1/2+(\varepsilon^2/2)\max(ff')+O(\varepsilon^3)$。若 $ff'$ 恒定，因为它是一周期函数 $f^2/2$ 的导数，常值必为零；于是 $f^2$ 恒定。非零常模的连续实函数不会过零，因而符号固定，这和半周期反对称矛盾。所以 $f$ 非零时 $ff'$ 不恒定，宽度系数严格正。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 导数下界是 $1-2\pi r c>0$。一周期内有 $r$ 个瓶颈 $x=j/r$，每个点的 $a=1$，而 $b=(2\pi r)^2c/2=2\pi^2r^2c$。代入得等待系数 $\pi r/\sqrt{2\pi^2r^2c}=1/\sqrt{2c}$，故旋转数比 $\sqrt\delta$ 的极限为 $\sqrt{2c}$。瓶颈变多的同时每个因曲率较大而等待较短，两个比例精确抵消。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 第一乘子的导数绝对值至多 $4\pi$，第二乘子至多 $3$；第一乘子绝对值至多 $2$，第二乘子的导数绝对值至多 $2\pi$，所以 $|\partial_x\Delta_\delta|\le16\pi c<1$，映射严格递增。零点在 $0,1/2$，$a$ 都是 $1$。第一乘子的二次系数为 $8\pi^2$，第二乘子在两点的值为 $3,1$，故 $b$ 依次是 $24\pi^2 c,8\pi^2 c$。等待系数相加为 $(1+1/\sqrt3)/\sqrt{8c}$，因此 $\rho(G_\delta)=\sqrt{8c}\,(1+1/\sqrt3)^{-1}\sqrt\delta+o(\sqrt\delta)$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** 去掉整数平移后，$F_\omega-m$ 的位移是 $-A-\delta-A\sin(2\pi x)$。用 $x\mapsto-x$ 共轭得到提升 $G_\delta(x)=-(F_\omega(-x)-m)$，位移为 $\delta+A(1-\sin(2\pi x))$，即例题中的向右瓶颈。反射使实值旋转数取反，由 $G_\delta^n(x)=-(F_\omega-m)^n(-x)$ 直接可见，故 $\rho(F_\omega)-m=-\sqrt{2A}\sqrt\delta+o(\sqrt\delta)$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 写 $F_\delta=T_{p/q}H_\delta$，其中 $H_\delta(x)=x+\delta+c(1-\cos(2\pi qx))$。两者交换，故 $F_\delta^n(x)=H_\delta^n(x)+np/q$。由 17.1 的同型计算，$\rho(H_\delta)=\sqrt{2c}\sqrt\delta+o(\sqrt\delta)$。再从返回映射检查：$F_\delta^q-p=H_\delta^q$，其零参数时的接触点与 $H_0$ 相同，共 $q$ 个，因为一直正向运动的点不能回到相同实位置。每个接触点上 $H'_0=1$，故用链式法则迭代 $q$ 次，将参数导数 $1$ 与相位二次系数 $2\pi^2q^2c$ 各乘 $q$。给定理 17.2 代入 $q$ 个等项，$\rho(H_\delta^q)$ 的首项为 $q\sqrt{2c}\sqrt\delta$；折回原步长除以 $q$，吻合前述答案。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 位移的相位导数绝对值不超过 $8\pi c<1$，所以仍是保向提升。唯一零点在 $0$ 模一，邻域中 $(1-\cos(2\pi x))^2=4\pi^4x^4+O(x^6)$，故二次系数为零。此时局部位移与 $\delta+x^4$ 可比。取固定小 $r$，端点超越量在小 $\delta$ 下为 $O(r^4)$；边缘积分误差仍有界，且用小半径内的导数上界进行单步比较，瓶颈步数与 $\int_{-r}^r(\delta+x^4)^{-1}dx$ 有相同阶数。令 $x=\delta^{1/4}y$，得到该积分等于 $\delta^{-3/4}\int_{-r/\delta^{1/4}}^{r/\delta^{1/4}}(1+y^4)^{-1}dy$，后一个积分趋向有限正数。瓶颈外每圈只需有界步数，故平均一圈步数是 $\delta^{-3/4}$ 阶；取倒数得题述结论。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 当 $v\ne0$，从（18.2）或 $K_D$ 的平移形式得到 $K_D=(D/v)(1-e^{-vL/D})$，是与 $x$ 无关的正数，故 $\rho=1/L,\ J=v/L$。当 $v=0$，$K_D=L,\ Z_D=L^2$，$\rho$ 仍均匀，$J=0$。由（18.3）两种情形的展开平均速度都为 $v$，负 $v$ 对应负向转动。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** $G(x)=-(V(x)-V(0))/D$，因 $V(L)=V(0)$ 而有 $A=0$。积分因子说明通量必须为零，且解成比例于 $e^G$，于是
$$
\rho(x)=\frac{e^{-V(x)/D}}{\int_0^L e^{-V(y)/D}\,dy}.
$$
净转速 $LJ$ 为零；这一结论只使用势能的周期性，不需要反射对称性。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 候选密度为 $\rho^\sharp(x)=\rho(-x)$，它仍归一、周期且正。代入（18.1）得 $b^\sharp(x)\rho^\sharp(x)-D(\rho^\sharp)'(x)=-b(-x)\rho(-x)+D\rho'(-x)=-J$。由定常解唯一，反射后的通量为 $J^\sharp=-J$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 此时 $A(F)=FL/D$。在 $F=0$，分子 $D(1-e^{-A(F)})$ 等于零而导数为 $L$。周期势使零偏置时的内积分独立于 $x$，且
$$
Z_D(0)=\left(\int_0^L e^{-V(x)/D}\,dx\right)
       \left(\int_0^L e^{V(x)/D}\,dx\right).
$$
故展开平均速度导数为 $L^2/Z_D(0)$。对 $e^{V/(2D)}$ 与 $e^{-V/(2D)}$ 用 Cauchy–Schwarz 得 $Z_D(0)\ge L^2$，等号恰在两者成比例即 $V$ 为常数时。固定 $D$ 下积分区域紧，因此这些求导步骤不存在无穷区域上的收敛问题。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** $b^\sharp(x)=-b(-x)$ 严格为正。第 18.3 节给其极限通量 $(\int_0^L dx/b^\sharp(x))^{-1}=(\int_0^L dx/|b(x)|)^{-1}$。再用反射使 $J$ 反号，故原模型的极限为 $-(\int_0^L dx/|b(x)|)^{-1}$。确定性轨道沿负方向转一圈，所用正时间恰为该积分，因此负号正确。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** $1-\cos x=x^2/2+O(x^4)$，所以 $\alpha=1/2$，窗口偏置为 $\delta=2^{-1/3}D^{2/3}a$。当 $\delta=0$，$a=0$，由（19.2）得 $J\sim 2^{-2/3}D^{1/3}/\mathcal I(0)$，平均速度再乘 $L=2\pi$。这里通量用的是净圈数，不能把它和角速度直接当成同一个数。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 积分展开为 $uz^2+u^2z+u^3/3$；等于 $u(z+u/2)^2+u^3/12$，由此核对（19.3）。定义 $\mathcal I$ 的被积项在 $u>0$ 严格为正，近零是 $u^{-1/2}$ 量级、无穷远由立方衰减控制。增大 $a$ 使每个 $u>0$ 的被积项严格减小，所以 $\mathcal I$ 严格递减。若需要导数，可在任意紧参数区间支配微分，得到 $-\sqrt\pi\int_0^\infty u^{1/2}e^{-a u-u^3/12}du<0$。故归一化通量尺度 $1/\mathcal I(a)$ 随偏置严格增加。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** 置 $s=u^3/12$，则 $u^{-1/2}du=12^{1/6}s^{-5/6}ds/3$，所以
$$
\mathcal I(0)=\frac{\sqrt\pi\,12^{1/6}}{3}\,\Gamma(1/6),
$$
其中 $\Gamma(q)=\int_0^\infty s^{q-1}e^{-s}\,ds$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 对 $a>0$ 置 $v=au$，得
$$
\sqrt a\,\mathcal I(a)=\sqrt\pi\int_0^\infty v^{-1/2}e^{-v}e^{-v^3/(12a^3)}\,dv .
$$
最后一个因子不超过一且趋于一，由控制收敛得极限 $\sqrt\pi\,\Gamma(1/2)=\pi$。因此缩放表达式 $\alpha^{2/3}D^{1/3}/\mathcal I(a)$ 在过渡函数的大正参数端等价于 $\alpha^{2/3}D^{1/3}\sqrt a/\pi=\sqrt{\alpha\delta}/\pi$。这一常数也可由确定性的瓶颈时间积分 $\int_{\mathbb R}dx/(\delta+\alpha x^2)=\pi/\sqrt{\alpha\delta}$ 独立核对。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 换元得
$$
\mathcal I(-A)=\sqrt\pi A^{1/4}\int_0^\infty v^{-1/2}
           e^{A^{3/2}\phi(v)}\,dv,\qquad
\phi(v)=v-v^3/12.
$$
$\phi'(v)=1-v^2/4$，故在正半轴唯一最大点为 $v=2$；$\phi(2)=4/3,\ \phi''(2)=-1$。在该点的小固定邻域，权 $v^{-1/2}$ 光滑，极大值二阶非退化，Laplace 法给积分主项 $2^{-1/2}e^{(4/3)A^{3/2}}\sqrt{2\pi/A^{3/2}}$。邻域外的有界部分与最大值隔开，零点处的 $v^{-1/2}$ 仍可积；无穷远 $\phi(v)$ 受负的立方项控制，故这些部分皆指数可忽略。连同外部的因子得到
$$
\mathcal I(-A)\sim \pi A^{-1/2}e^{(4/3)A^{3/2}} .
$$
它描述负偏置一侧：归一化通量是该量的倒数，扩散必须跨过局部逆漂移带，过渡函数的这一侧呈指数小量。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** $\Delta=2\cdot3-1=5$，原点及纯模式强度为 $(0,0),(2,0),(0,1)$。混合强度为
$$
 X_*=(3\cdot4-1\cdot3)/5=9/5,\qquad
 Y_*=(2\cdot3-1\cdot4)/5=2/5.
$$
两项均正，$\Delta>0$，故对应的四个混合振幅平衡局部渐近稳定。纯 $x$ 模式的横向特征值为 $3-4/2=1>0$，纯 $y$ 模式的横向特征值为 $4-3/3=3>0$；各自还有负的本模态特征值，故两个纯模式都是鞍点。原点的两个线性增长率均正，是排斥平衡。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** $\Delta=1-4=-3$，式 (20.3) 给 $X_*=Y_*=1/3$。在正振幅象限取 $x=y=1/\sqrt3$，则
$$
 J_*=-2\begin{pmatrix}1/3&2/3\\2/3&1/3\end{pmatrix}.
$$
沿向量 $(1,1)$ 和 $(1,-1)$ 的特征值分别为 $-2$ 与 $2/3$，故混合平衡为鞍点。两纯模式的横向特征值均为 $1-2=-1$，各自另有本模态特征值 $-2$，两者都局部渐近稳定。所以在强度象限中有两个稳定纯模式；原振幅的符号对称会将每个非零纯模式对应到两个符号分支。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** $\Delta=2\cdot2-1\cdot3=1$，纯 $x$ 模式强度为一，横向失稳阈值 $\nu=c\mu/a=3$。令 $\delta=\nu-3$，式 (20.5) 给
$$
 Y_*=2\delta,\qquad X_*=1-\delta.
$$
严格正的混合平衡存在当且仅当 $0<\delta<1$，在靠近零的范围内其振幅分支为 $x=\pm\sqrt{1-\delta}$、$y=\pm\sqrt{2\delta}$。它们在 $\delta=0$ 接到相应纯 $x$ 支。由于 $\Delta>0$，这些混合平衡在可行区间内局部渐近稳定；纯 $x$ 支在 $\delta>0$ 的横向特征值为正，已经失去横向稳定性。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** $\Delta=1\cdot4-2\cdot2=0$，两个平衡方程分别为 $X+2Y=3$ 与 $2X+4Y=\nu$，系数第二行恰是第一行的两倍。若 $\nu=6$，这两个方程相容但不独立，严格正混合强度是线段 $X+2Y=3$ 的内部，即 $0<Y<3/2$、$X=3-2Y$，另有两个端点纯模式。若 $\nu=5$，第二式与第一式不相容，故没有混合强度。公式 (20.3) 通过非零行列式反解线性系统，行列式为零时不能直接除以它，必须检查相容性。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 对一个符号选择 $(x,y)$，另一个符号选择可写为 $(s_1x,s_2y)$，$s_1,s_2\in\{-1,1\}$。令 $D=\operatorname{diag}(s_1,s_2)$，则 $D^{-1}=D$。Jacobian 的对角元只依赖于 $x^2,y^2$，非对角元均含 $xy$；因而
$$
 J(s_1 x,s_2 y)=DJ(x,y)D^{-1}.
$$
这是精确相似变换，所以特征多项式与全部特征值、代数重数一致。各符号选择的局部稳定分类必相同，且不只因为行列式相同。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 两平衡方程是 $2X_*+Y_*=3$、$X_*+2Y_*=3$，得 $X_*=Y_*=1$。令 $u=X-1,v=Y-1$，选 $\mathcal V=\phi_1(X)+\phi_1(Y)$，由 (21.2)
$$
 \dot{\mathcal V}=-2(u,v)\begin{pmatrix}2&1\\1&2\end{pmatrix}(u,v)^{\mathsf T}
 =-4(u^2+uv+v^2).
$$
中间矩阵特征值为一和三，最小特征值 $\lambda=1$，故 $\dot{\mathcal V}\le-2(u^2+v^2)$。其符号只有在 $u=v=0$ 时为零，配合正象限内的紧子水平集，定理21.1 给出全局收敛。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** $\kappa=3>1$ 且 $X(0)=1<4=Y(0)$，故属于纯 $y$ 模式的吸引域。初始比值为 $1/4<1$，且
$$
 (\log R)'=2(3-1)(X-Y)=4(X-Y)<0
$$
只要 $R<1$ 便严格为负，所以比值一直下降而不会越过一。由定理21.2，强度趋于 $(0,\mu)=(0,2)$，比值趋零。换回振幅，幸存的 $y$ 分量绝对值趋于 $\sqrt2$，符号由初始 $y$ 决定。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 初值在不变对角线上，两强度始终相等。令共同值为 $z(t)$，方程化为 $\dot z=2z(1-3z)$，初值 $z(0)=1/6$、载容量 $1/3$。分离变量得到
$$
 X(t)=Y(t)=\frac{1/3}{1+((1/3)/(1/6)-1)e^{-2t}}
 =\frac{1}{3(1+e^{-2t})}.
$$
在 $t=0$ 值为 $1/6$，$t\to\infty$ 时共同值趋于 $1/3$，恰是 $\mu/(1+\kappa)$。虽然该点在强竞争模型全平面中为鞍点，但沿对角分界线的轨道会趋于它。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** $\kappa=1$ 时 $R=X/Y$ 恒为 $1/2$，总强度初值为六，满足 $\dot S=2S(3-S)$。载容量三，显式解是
$$
 S(t)=\frac3{1+(3/6-1)e^{-6t}}=\frac3{1-\tfrac12e^{-6t}}.
$$
保持比值 $1/2$ 给 $X(t)=S(t)/3$、$Y(t)=2S(t)/3$。因此最终强度为 $(1,2)$ 而非相等的 $(3/2,3/2)$；在临界耦合下平衡是一条线段，初值的两模式比例持续保留，不能仅由交换对称性推断最终强度必相等。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 第一方程含因子 $X$，由轴不变性 $X(t)=0$，第二方程变为 $\dot Y=2Y(\mu-Y)$。初值正时显式解
$$
 Y(t)=\frac\mu{1+(\mu/Y(0)-1)e^{-2\mu t}}
$$
趋于 $\mu$；最终强度为 $(0,\mu)$，对所有 $\kappa>0$ 均成立。定理21.1 和定理21.2 的弱竞争结论所要求的初值在严格正象限 $X>0,Y>0$，此初值在边界，不能套用共存结论。原振幅中 $x(t)=0$，$y(t)$ 的符号不变，故最终为 $(0,\operatorname{sgn}(y(0))\sqrt\mu)$。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 由于 $DF(x)=A$ 恒定，$BDF(x)=A^{-1}A=I$，所以可取 $\rho=L=0$。此时 $\eta=\|A^{-1}(Ax_0-b)\|=\|x_0-A^{-1}b\|$，(22.3) 变成 $q=0<1$、$\eta\le r$。校正映射为
$$
 T(x)=x-A^{-1}(Ax-b)=A^{-1}b ,
$$
故一次迭代就达到准确根，与球内起点无关。误差恰为 $\eta$，因 $r\ge\eta$，(22.4) 的上界 $\min(r,\eta)=\eta$ 也是精确的。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 代入数据得
$$
 q=\frac1{10}+\frac2{20}=\frac15<1,\qquad
 \eta+\rho r+\frac12 Lr^2
 =\frac1{100}+\frac1{200}+\frac1{400}
 =\frac7{400}<\frac1{20}.
$$
两个认证条件均通过，故闭球内有唯一真根。误差界计算为
$$
 \min\left(\frac1{20},\frac{1/100}{1-1/5}\right)=\frac1{80}.
$$
后一数值比原球半径小，且证明依赖已验证的三个常数，而非仅观察残差。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 仍用例22.2 的 $\rho=0$、$L=5/7$，半径改为 $2$ 后
$$
 q=0+\frac57\cdot2=\frac{10}{7}>1,
$$
所以收缩条件不通过，定理不对这个大区间作肯定判断。之前取 $r=1/20$ 得到的收缩系数为 $1/28$，自映射也已通过；大球中的导数估计变弱并没有改变小球里的估计及其证明。因此原来的唯一根结论仍有效。这里证书失败只表明此半径不能由当前条件验证，不能据此否定根的存在。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** $DF(x)=2x$，在中心 $0$ 有 $DF(0)=0$，因此任何有限实数 $B$ 都满足
$$
 |1-BDF(0)|=|1-0|=1 .
$$
中心误差上界 $\rho$ 至少为一，最小可能值正是一。由于 $Lr\ge0$，所有正半径都满足 $q=\rho+Lr\ge1$，不可能达到收缩条件。重根 $0$ 确实存在，但导数为零，所以也不可能得到定理所保证的导数可逆性。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 由 (22.5)，在整个被认证的球内，
$$
 \|DF(x)^{-1}\|\le\frac{\|B\|}{1-q}
 \le\frac2{1-1/3}=3 .
$$
若方程是可微参数族 $F(x,s)=0$，并在根附近有可微解图，那么隐函数定理及链式法则给出 $x'(s)=-D_xF(x(s),s)^{-1}D_sF(x(s),s)$。在逆界及 $\|D_sF\|\le C$ 有效的解图片段上，速度不超过 $3C$，积分得位置偏差不超过 $3C|s_1-s_2|$。如果只知道两个离散参数之间的方程差，仍需证明其间解图存在并控制沿图的参数变化，或另行求扰动方程的证书；单一局部逆界本身不能保证任意有限参数跳跃的根误差。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 有
$$
 q=\frac14+2\frac1{16}=\frac38<1,\qquad
 h=\frac1{64}+\frac1{4}\frac1{16}
       +\left(\frac1{16}\right)^2=\frac9{256}.
$$
由于 $r=16/256$，严格自映射余量为 $7/256>0$。另一个误差界为 $\eta/(1-q)=(1/64)/(5/8)=1/40$，比 $h=9/256$ 更小，所以 (23.4) 给 $1/40$。只要题中的统一导数界确实在整条管上成立，该根误差界就对区间全部参数有效。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 固定物理参数求 $x$ 时，$D_xF=2x$，在 $(0,0)$ 为零。增广方程却有
$$
 D_zG=\begin{pmatrix}2x&-1\\1&0\end{pmatrix},
 \qquad \det D_zG=1.
$$
因此增广导数处处可逆。第二个方程给 $x=s$，第一个随即给 $\lambda=s^2$，所以 $z_*(s)=(s,s^2)$，其切向量为 $(1,2s)$，在折点为 $(1,0)$。这里改变的是方程和局部坐标，未改变原解集；折点处的物理参数导数 $d\lambda/ds$ 为零，正是原物理参数不能当作局部单值坐标的原因。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 第二根到第一中心的距离由三角不等式不超过
$$
 \frac1{50}+\frac3{100}=\frac1{20}
 <\frac3{50}.
$$
于是第二根落在第一球内，且两球认证的是同一方程，第一球的唯一性给出同根。反之，对于 $G(z)=z^2-1$，以 $-1,1$ 为中心并各取半径 $11/10$，区间分别为 $[-21/10,1/10]$、$[-1/10,21/10]$。两区间交集 $[-1/10,1/10]$ 非空，但第一球仅有根 $-1$，第二球仅有根 $1$，故相交不推出同根。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 定理23.1 在整条已经认证的根曲线上给出
$$
 \|z_*'(s)\|\le\frac{M}{1-q}\|D_sG\|
 \le\frac3{3/4}\cdot2=8.
$$
对 $s_1,s_2$ 同属认证参数区间的任意两点，沿根函数积分，得到
$$
 \|z_*(s_2)-z_*(s_1)\|
 \le\left|\int_{s_1}^{s_2}\|z_*'(s)\|\,ds\right|
 \le8|s_2-s_1|.
$$
端点亦可通过连续性取极限。该结论不保证未认证参数区间中的速度。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 代入增广方程，
$$
 G(c(s),s)=
 \begin{pmatrix}s^2-s_0^2-2s_0(s-s_0)\\s-s\end{pmatrix}
 =\begin{pmatrix}(s-s_0)^2\\0\end{pmatrix}.
$$
其 Euclid 范数准确为 $(s-s_0)^2$，故 (23.9) 在 $K=2$ 时等号成立：残差的零阶与一阶项被真实中心及切向量消去。用例中的 $B$ 时 $\|B\|=1$，在 $|s-s_0|\le\Delta s$ 上可取 $\eta=\Delta s^2$。若 $|s|\le S$，还可由 (23.8) 取 $\rho=2S,L=2$。只有找到正半径 $r$ 使 $2S+2r<1$、$\Delta s^2+2Sr+r^2<r$，并确保相应整个闭管处于方程的可微区域内，才可用定理23.1 认证整段；单凭二阶残差小仍不足以声称认证完成。

</div>

## 第二十四章

[回到本章习题](24_quadratic_lyapunov_stability_with_jacobian_enclosures.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** $p_-=p_+=1$，$\widehat A^\mathsf TP+P\widehat A=-4$，所以取 $q=4$。式 (24.2) 给 $q_*=4-2(1)(1/4)=7/2$，故 $|x(t)|\le e^{-7t/4}|x(0)|$。该最坏指数可由 $A=-7/4$ 实现。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 写成 $A=-I+N$，其中 $N_{12}=4$ 且 $N^2=0$，则 $e^{At}=e^{-t}(I+tN)$。故 $x(t)=e^{-t}(1+4t,1)^\mathsf T$，平方范数的初始导数为 $-2\cdot2+8=4>0$。而取 $P=\operatorname{diag}(1,9)$ 的 (24.3) 给 $\|x(t)\|\le3 e^{-t/18}\|x(0)\|$，其初始系数三给短时间欧氏增长留有空隙，不与衰减证书矛盾。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** $e^{A^\mathsf T t}e^{At}=\operatorname{diag}(e^{-2at},e^{-2bt})$，故 $P=\operatorname{diag}(1/(2a),1/(2b))$。左右乘法给 $A^\mathsf TP+P A=\operatorname{diag}(-1,-1)$，亦可逐坐标核对度量中的衰减。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 可用 $q_*=2,p_-=p_+=1,L=1$。在 $r=1/2$，导数衰减余量为 $2-2(1)(1)(1/2)=1>0$。给出的不变区域是欧氏闭球 $\|x\|\le1/2$；在其中 $d\|x\|^2/dt\le-\|x\|^2$，所以 $\|x(t)\|\le e^{-t/2}\|x(0)\|$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 两者的零点都严格是零，任何指定的以零为中心的区间都可同样包围它。前一向量场的 Jacobian 为 $+1$，非零扰动 $x(t)=e^t x(0)$ 远离零；后一向量场的 Jacobian 为 $-1$，$x(t)=e^{-t}x(0)$ 衰减。根是否存在与这两条轨道的时间行为是两个不同事实。

</div>

## 第二十五章

[回到本章习题](25_monodromy_residuals_and_discrete_lyapunov_certificates.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** $q=1-0.49=0.51$，交叉项界为 $2(0.7)(0.05)=0.07$，二次项界为 $0.05^2=0.0025$，故 $q_*=0.4375=7/16$。$p_+=1$，得到 $\rho(M)\le\sqrt{1-7/16}=3/4$，也等于该标量区间上的最大可能模。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 直接相乘得
$$
 P-\widehat M^\mathsf TP\widehat M=
 \begin{pmatrix}3/4&-1/2\\-1/2&2\end{pmatrix}.
$$
减去 $I/2$ 后，首主子式为 $1/4$，行列式为 $(1/4)(3/2)-(1/2)^2=1/8$，故可取 $q=1/2$。由 $\|\widehat M\|_F=\sqrt{3/2}$、$p_+=4$，误差两项总和至多 $\sqrt{3/2}/5+1/400<1/4$，于是 $q_*>1/4$、$\rho(M)<\sqrt{15/16}<1$。但 $\widehat M(0,1)^\mathsf T=(1,1/2)^\mathsf T$ 的欧氏范数为 $\sqrt5/2>1$，正是普通范数下的放大。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 向量 $(1,0)^\mathsf T$ 的一步后值还是它自己，所以在任何正定度量下都不会严格缩短，全空间证书不存在。限制在第二坐标后，取标量 $P=1$、$\delta=0$，则 $q=1-e^{-4T}>0$，一步的严格收缩因子正是 $e^{-2T}$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 近似残差 $R(t)=-1+(1-t)=-t$，初值无误差，因此误差界为
$$
 \int_0^T e^{-(T-s)}s\,ds=T-1+e^{-T}.
$$
代 $T=1/2$ 得 $e^{-1/2}-1/2$。此例因误差积分里的贡献同号，界恰等于真实误差 $|e^{-1/2}-(1-1/2)|$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 从 $F(0)=0$ 出发，在零点至 $x$ 的线段上积分导数，
$$
  \|F(x)\|_P\le\int_0^1\|DF(tx)x\|_P\,dt\le c\|x\|_P .
$$
球性保证线段留在定义域。若球半径为 $r$，则像在半径 $cr$ 的同心球中，不会离开原球。逐次迭代得 $\|F^m(x)\|_P\le c^m\|x\|_P$。

</div>


## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

对角矩阵的最小奇异值是各对角差模长的最小，且在 $|z|=1$ 时 $|z-\lambda|\ge|1-|\lambda||$。这里三个距离下界分别为 $2/3,1/4,1/4$，故 $\gamma\ge1/4>0.2$。定理26.1给真实矩阵恰两根在单位圆内、一根在外，没有根在单位圆上（按代数重数计）。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

充分条件 $1/3-\pi/J>1/6$，即 $J>6\pi$。因此 $J=19$ 足够（该整数是基于线性弧长上界 $\pi/J$ 的充分选择，并未声称一定是精确弦长判据的最优采样数）。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$d=1-a=0.1$，(26.6) 给充分半径 $\delta<0.01/10.1=1/1010$。显式越界条件 $\epsilon>d^2/K=0.01/10=0.001$。取 $\epsilon=0.002$，最大特征值 $0.9+\sqrt{0.02}>1$，故有不稳定乘子。它与近似特征值的标量距离原本为 $0.1$，远大于此次矩阵扰动范数，显示非正规问题不能用标量间隔直接认证。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

近似逆下界 $b_j\ge(1-1/10)/5=0.18$。整轮廓上 $\gamma\ge0.18-0.02=0.16$，大于 $\delta=0.12$，证书足够。真实矩阵在轮廓上的最小奇异值至少 $\gamma-\delta\ge0.04$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

取 $\widehat M=0$ 的二阶零矩阵以及半径 $1/10$、圆心零的圆。它有零特征值的代数重数二。扰动 $E=\operatorname{diag}(\epsilon,-\epsilon)$，$0<\epsilon<1/10$，得到两个不同特征值 $\pm\epsilon$，仍全部在圆内。对原矩阵在轮廓上 $\gamma=1/10$，扰动范数为 $\epsilon<\gamma$，定理26.1保证总计数二不变；它只计内部代数总重数，不要求单根位置或重数保持。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

矩阵有不同特征值 $1/2$ 与 $2$，只有第一个在圆内。投影可写为 $P=(M-2I)/(1/2-2)$（在两个本征空间分别取一和零），得
$$
 P=\begin{pmatrix}1&-2/3\\0&0\end{pmatrix}.
$$
直接乘得 $P^2=P$，但 $P^\mathsf T\ne P$（非零非对角项仅在左上三角），所以不是欧氏正交投影。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

单位圆弧长因子为一，故 (27.2) 给
$$
 \|P-\widehat P\|_2\le 0.01/[0.25(0.25-0.01)]=1/6 .
$$
由命题27.3，对应两像空间的对称间隙距离同样至多 $1/6$。这并不要求两个投影本身是正交投影。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

在 $J$ 上，逆为 $(z-1/2)^{-1}I_2+(z-1/2)^{-2}N$，其中 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$。单位圆围住 $1/2$，积分除以 $2\pi i$ 后只留下单位阵（高阶极点的留数零）；在标量块 $2$ 上则积分为零。因此 $P=\operatorname{diag}(I_2,0)$。$J$ 的广义特征空间维数二（整个块），即使普通本征空间只有一维，其代数重数仍为二，Riesz 投影将整个块保留下来。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

圆周弧长因子等于半径一，故 Lipschitz 上界为 $B/\gamma_0^2\le2/(1/5)^2=50$。当参数距离不超过 $10^{-3}$，投影范数差至多 $0.05$。同样的系数给子空间间隙界。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

内部根 $a$ 的投影为
$$
 P=\frac{M-bI}{a-b}
     =\begin{pmatrix}1&K/(a-b)\\0&0\end{pmatrix}.
$$
它只有一个非零行，范数为 $\sqrt{1+K^2/(a-b)^2}$，即该行的 Euclidean 长度（亦可由 $PP^\mathsf T$ 的唯一非零特征值得到）。当 $a,b$ 固定而 $|K|\to\infty$ 时，范数无界。谱间隔并没有控制非正规不变空间之间的夹角，这正是必须用轮廓逆或奇异值界而不能只看谱点距离的一个原因。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

在零附近最大特征值为 $2+t$，单位向量可取恒定 $u=e_1$。故 $\lambda'=1,\lambda''=0,u'=0$。$A'= \operatorname{diag}(1,-1)$，$A''=0$，$A'u=e_1$ 没有正交补分量，(28.3) 和 (28.4) 的耦合项均为零，完全一致。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$\lambda_+(0)=2,\lambda_-(0)=-2$，可取 $u_+(0)=(1,1)^\mathsf T/\sqrt2$，$u_-=(1,-1)^\mathsf T/\sqrt2$。$A'u_+=u_-$，故 $\lambda_+'(0)=0$，$u_+'(0)=u_-/(2-(-2))=u_-/4$，$\lambda_+''(0)=2/(2-(-2))=1/2$。此处单位特征向量的分支取与 $u_+(0)$ 同向，导数正交于它。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

中间特征值 $\lambda=0$ 对应 $u=e_2$。第一种扰动 $Bu=e_1$，唯一非零耦合分母为 $0-2=-2$，由 (28.4) 二阶导数 $2/(-2)=-1$。第二种扰动 $Bu=e_3$，分母为 $0-(-1)=1$，二阶导数为二。中间特征值的两种曲率符号均可出现。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

(28.3) 给 $\|u'\|_2\le0.1/0.4=1/4$，$\|P'\|_2=\|u'\|_2$ 具有同样的上界。(28.5) 给曲率附加项绝对值 $\le2(0.1)^2/0.4=0.05=1/20$。这些是保证值，并不意味着实际导数恰达到上界。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

引理28.5给每个排序特征值位移至多一，故目标与其他特征值的距离至少 $3-2=1>0$，仍单重。若位移上界为二，只得到 $3-4=-1$ 的无用下界，不能保证目标仍单重；也不能据此判断必然出现重根，需要更细谱证书。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$\lambda_0=1,r=2$，外部谱值 $C=4$，$B_{11}=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，其降序特征值为三、一。依 (29.2)，正侧两个降序谱分别为 $1+3t+O(t^2)$ 与 $1+t+O(t^2)$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$R=1/(4-1)=1/3$，上右块 $B_{12}=(3,0)^\mathsf T$，故 $L=(1,0)^\mathsf T$，
$$
 K=\begin{pmatrix}0&0&1\\0&0&0\\-1&0&0\end{pmatrix}.
$$
$[A_0,K]_{12}$（这里下标表示分块）等于 $\lambda_0 L-LC=(1,0)^\mathsf T-4(1,0)^\mathsf T=(-3,0)^\mathsf T$，正好消去 $B_{12}$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

$B_{11}=0,D=0,R=1/5$。于是
$$
 H_2=-\tfrac15\begin{pmatrix}9&12\\12&16\end{pmatrix}.
$$
该矩阵为秩一，特征值零和 $-(9+16)/5=-5$，故两个谱展开分别为 $o(t^2)$、$-5t^2+o(t^2)$。事实上第一条精确为零，方向是正交于 $(3,4)$ 的重空间向量。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

$\beta=1,R=1/2$；耦合修正 $B_{12}RB_{21}=\operatorname{diag}(2,0)$，故 $H_2=\operatorname{diag}(1,2)$。降序二阶系数为二、一，所以两侧参数上的簇降序展开分别为 $t+2t^2+o(t^2)$ 和 $t+t^2+o(t^2)$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

$\epsilon/(g_0-2\epsilon)\le(1/5)/(2-2/5)=1/8$，故 $\|w\|\le\|v\|/8$，且 $v\ne0$ 因原向量归一。平方后代入 $\|v\|^2=1-\|w\|^2$ 得 $65\|w\|^2\le1$，所以 $\|w\|\le1/\sqrt{65}$。比仅用 $\|v\|\le1$ 得到的 $1/8$ 稍紧。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

由迹与差得到 $b=2,x=2,y=3$，故 $r=\sqrt{13}$，谱值为 $2\pm\sqrt{13}$。代 (30.3)，最大谱投影为
$$
 P_+=\frac12\begin{pmatrix}
 1+2/\sqrt{13}&3/\sqrt{13}\\
 3/\sqrt{13}&1-2/\sqrt{13}
 \end{pmatrix}.
$$
它对称、迹为一且平方为自身，因为 $T(2,3)^2=13I$；故确为一维正交投影。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

初始二重值 $\lambda_0=2$，外部值为五。用 (30.5)，两个压缩导数分别是 $\operatorname{diag}(1,-1)$ 与 $\begin{pmatrix}1&1\\1&1\end{pmatrix}$，即 $T(1,0)$ 和 $I+T(0,1)$。因此 $J=I_2$、$Db(0)u=t$。由 (30.7) 得
$$
 \lambda_\pm(s,t)=2+t\pm\sqrt{s^2+t^2}+O(s^2+t^2).
$$
该展开对所有趋向原点的方向统一，第三坐标耦合不进入一阶。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

令 $h=\|u\|$，$J=\operatorname{diag}(2,1)$ 的奇异值为一、二。故
$h-3h^2\le \|F(u)\|\le2h+3h^2$。当 $0<h\le1/6$，有 $3h^2\le h/2$，从而 $h/2\le\|F(u)\|\le5h/2$。谱隙是 $2\|F(u)\|$，乘二即得所需严格正的下界与上界。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

此时 $F(s,t)=(s^2,t)$，故 $F=0$ 等价于 $s=t=0$，重谱点孤立；导数 $J=\begin{pmatrix}0&0\\0&1\end{pmatrix}$ 为奇异矩阵。沿 $u=(s,0)$ 非零趋于原点时，谱隙为 $2s^2$，与 $\|u\|=|s|$ 的比值为 $2|s|\to0$。因此任何固定 $c>0$ 的统一线性下界都不成立。孤立重合与横截条件的差别正在分裂的阶数。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

由 (30.8)，$Db(0)v=1-3=-2$，$\|Jv\|=\sqrt{4+1}=\sqrt5$，最大谱值沿 $v$ 的单侧导数为 $-2+\sqrt5$。沿 $-v$ 则是 $2+\sqrt5$。两导数之和 $2\sqrt5$ 非零，而如果存在 Fréchet 导数，则线性性要求两者和为零，因此原点不可微。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

取连续抬角 $\theta(a)=4\pi a$，由 (31.1) 最大特征向量为 $(\cos(2\pi a),\sin(2\pi a))^{\mathsf T}$。抬角总增量为 $4\pi$，绕数 $w=2$，终点向量为自身，符号 $(-1)^2=+1$。绕数二和零的闭路径虽然不同，这个符号指标只记录绕数的奇偶性。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

写 $z(a)=J(\cos(2\pi a),\sin(2\pi a))^{\mathsf T}$，$J=\operatorname{diag}(2,-3)$。用非奇异矩阵族 $\operatorname{diag}(2-v,-3+2v)$，$0\le v\le1$，给出从 $J$ 到 $\operatorname{diag}(1,-1)$ 的非零闭路径同伦。后一路径的抬角为 $-2\pi a$，所以原路径绕数为 $-1$；最大特征线连续单位向量终点为初值的相反数。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

取 $z^{(v)}(a)=(2+(1-v)\cos(2\pi a),(1-v)\sin(2\pi a))$。第一个坐标始终至少为一，所以整族路径非零、各自闭合；$v=1$ 为常值 $(2,0)$，绕数零。由引理31.2，原路径绕数也是零，故终点符号 $+1$。虽然参数曲线为圆形，其是否围住无迹坐标的零点才是关键。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

取直线同伦 $z^{(v)}=z_0+v(z_1-z_0)$，$0\le v\le1$。反三角不等式给 $\|z^{(v)}(a)\|\ge2-v/2\ge3/2>0$，每个 $v$ 的路径亦首尾闭合，故引理31.2给绕数相同。定理31.3的符号只由绕数奇偶决定，故两条对应无迹对称矩阵路径的最大、最小实特征线都具有相同的终点符号。加任意连续闭合标量部分亦不改变结果。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

前三个内积均为 $\cos(\pi/4)=1/\sqrt2>0$，最后一个为 $\cos(3\pi/4)=-1/\sqrt2<0$，于是乘积 $S=-1$。正谱投影为
$$
 P(a)=\tfrac12[I+T(\cos(2\pi a),\sin(2\pi a))].
$$
其导数是 $\pi T(-\sin(2\pi a),\cos(2\pi a))$，故由 (30.1) 的平方关系知算子范数为 $\pi$。每段长度为 $1/4$，有 $\pi/4<1$，定理31.4的采样证书成立，离散乘积必是真实连续路径的终点符号。

</div>
