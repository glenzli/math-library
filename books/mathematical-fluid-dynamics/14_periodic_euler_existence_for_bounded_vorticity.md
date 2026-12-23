# 第十四章　只给一份有界涡量，怎样造出完整的无黏流

把染料交给一套指定速度，染料会被带走；Euler 流的难处是指定速度本身又由刚被带走的涡量决定。上一章解决了「给定速度后，粒子往哪里去」；这一章要把重建和输运接成闭环。关键是先把速度核的奇点磨平，但不在拉格朗日标签上磨平初始涡量，再利用保面积把界传到极限。

## 14.1　给定的数据与要求的闭环

在 $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ 上固定未归一化面积 $dx$，记全空间面积为 $\mathsf A$。[上一章](13_bounded_vorticity_and_unique_particle_paths.md)的核 $K=\nabla^\perp G$ 满足 $K\in L^1$、$\int K=0$；卷积 $K*\omega$ 对零均值涡量给出零均值无散速度，符号约定为 $\operatorname{curl}u=\partial_xu_2-\partial_yu_1$。令初始涡量 $\omega_0\in L^\infty$ 具有零均值，$H=\|\omega_0\|_\infty$，并指定平均速度 $m\in\mathbb R^2$。零均值并非技术方便：周期向量场的旋度对常数测试总为零。

要求 $X_t$ 是从初始标签 $a$ 到时刻 $t$ 位置的流，同时有
$$
\dot X_t(a)=u(t,X_t(a)),\quad
\omega(t,x)=\omega_0(X_t^{-1}(x)),\quad
u(t,x)=m+K*\omega(t,\cdot)(x).
\tag{14.1}
$$
速度要看所有当前粒子的位置；因此不能先随意指定 $X_t$，再把最后一式当作运动已经完成。

## 14.2　先造一族没有奇点的自洽流

**定理 14.1（有界涡量的周期 Euler 存在性）。** 对上述 $\omega_0,m$，存在所有 $t\ge0$ 上的连续速度 $u$ 与联合连续的流 $X_t$，满足 (14.1)，且每个 $X_t$ 是保持面积的同胚，$X_0$ 为恒等。所有 $1\le p\le\infty$ 的涡量范数不随时间改变。涡量满足带初值的分布输运方程
$$
\int_0^T\!\int_{\mathbb T^2}
\omega(\partial_t\phi+u\cdot\nabla\phi)\,dx\,dt+
\int_{\mathbb T^2}\omega_0(x)\phi(0,x)\,dx=0
\tag{14.2}
$$
（$\phi$ 光滑，周期，且 $\phi(T,\cdot)=0$）。速度满足分布意义下的不可压 Euler 动量方程。

**证明。** 取非负光滑周期磨平核 $\eta_\epsilon$，积分为 $1$，在原点附近缩小支撑；令 $K_\epsilon=\eta_\epsilon*K$。它无散、光滑、均值为零，且 $\|K_\epsilon\|_1\le\|K\|_1$、$K_\epsilon\to K$ 于 $L^1$。为解近似问题，把位置写为 $a+Y(t,a)$（读作模周期），在 Banach 空间 $C(\mathbb T^2;\mathbb R^2)$ 上考虑
$$
\partial_tY(t,a)=m+
\int_{\mathbb T^2}K_\epsilon(a+Y(t,a)-b-Y(t,b))\,\omega_0(b)\,db,
\quad Y(0,a)=0 .
\tag{14.3}
$$
右侧对 $Y$ 的上确界范数全局 Lipschitz，常数可取 $2\|DK_\epsilon\|_\infty\|\omega_0\|_1$，并由 $|m|+\|K_\epsilon\|_\infty\|\omega_0\|_1$ 全局有界。在短时间把右侧积分到 $Y$ 是压缩映射，分段逐次延拓即得所有时间的解。这里初始涡量仅需可积来定义该近似；尚未用到 $H$ 的一致界。

写 $X^\epsilon_t(a)=a+Y(t,a)$，并定义
$$
u_\epsilon(t,x)=m+\int_{\mathbb T^2}K_\epsilon(x-X^\epsilon_t(b))\,\omega_0(b)\,db.
$$
它连续于时间，光滑于空间且无散；(14.3) 恰说 $X^\epsilon_t$ 是它的流。空间变分方程给 $\frac{d}{dt}\det D_aX^\epsilon_t=(\operatorname{div}u_\epsilon)(t,X^\epsilon_t)\det D_aX^\epsilon_t=0$。初始行列式为 $1$，逆流由反向时间方程得到，所以 $X^\epsilon_t$ 保持面积。于是 $\omega_\epsilon=\omega_0\circ(X^\epsilon_t)^{-1}$ 的 $L^\infty$ 范数确为 $H$，并且
$$
u_\epsilon=m+K_\epsilon*\omega_\epsilon
=m+K*(\eta_\epsilon*\omega_\epsilon).
$$
$\eta_\epsilon*\omega_\epsilon$ 仍有零均值，绝对值不超过 $H$。因此第十三章的速度连续模和轨迹 Hölder 界以同一常数适用于所有 $\epsilon$，虽然 $\|DK_\epsilon\|_\infty$ 可能趋于无穷。另有统一的速度界 $M=|m|+H\|K\|_1$，提供时间方向的等度连续性。

## 14.3　先取流的极限，再处理速度核的奇点

继续证明定理 14.1。固定有限的 $T$。Arzelà–Ascoli 给出一列 $X^\epsilon$ 在 $[0,T]\times\mathbb T^2$ 一致趋于 $X$。对反向时间方程应用同一轨迹界，存在与 $\epsilon$ 无关的连续函数 $h_T$，$h_T(0)=0$，使对所有 $s\le T$，
$$
d(a,b)\le h_T\bigl(d(X^\epsilon_s(a),X^\epsilon_s(b))\bigr).
$$
故极限 $X_s$ 单射。对任意 $x$ 取每个 $X^\epsilon_s$ 的原像，在紧致标签空间中取收敛子列，极限就是 $x$ 在 $X_s$ 下的原像，所以 $X_s$ 满射。$X_s$ 是连续双射且空间紧致，故有连续逆；把 $s$ 与位置一起看，$(s,a)\mapsto(s,X_s(a))$ 也是紧致空间上的连续双射，逆联合连续。对任意连续函数 $f$，$\int f(X^\epsilon_s(a))\,da=\int f(x)\,dx$，一致收敛给 $X_s$ 也保持面积。逐次在整数长度时间窗取子列，再对角抽取，可以令同一极限在所有紧时窗成立。

定义 $\omega(t)=\omega_0\circ X_t^{-1}$、$u(t)=m+K*\omega(t)$；可取 $\omega_0$ 的任意 Borel 代表元，保面积使零集修改不影响所得等价类。为证明速度一致收敛，任取光滑核 $J$ 在 $L^1$ 中逼近 $K$。因近似流和极限流都保面积，替换核造成的误差一致满足
$$
\left|\int (K_\epsilon-J)(x-X^\epsilon_t(b))\omega_0(b)\,db\right|\le H\|K_\epsilon-J\|_1
$$
（极限一侧为 $H\|K-J\|_1$）。用 $J$ 积分的两个表达式之差，则由 $J$ 的一致连续性与 $X^\epsilon\to X$ 在时空一致收敛而趋零。先令 $\epsilon\downarrow0$、再令 $\|K-J\|_1\downarrow0$，得到 $u_\epsilon\to u$ 在紧时窗一致；也得到 $u$ 连续。此处不能直接对奇异核的点值使用有界收敛。

用连续速度的积分形式，
$$
X^\epsilon_t(a)=a+\int_0^t u_\epsilon(s,X^\epsilon_s(a))\,ds
\pmod{2\pi}.
$$
被积向量在紧时窗一致收敛到 $u(s,X_s(a))$，故可取极限而得真实轨迹方程。面积保持给 $L^p$ 范数守恒。把 $\phi(t,X_t(a))$ 对 $t$ 求导并乘 $\omega_0(a)$ 积分，随后用保面积变量替换，得到 (14.2)，包括正确的初始端点项。

## 14.4　为什么涡量闭环确实给 Euler 动量方程

继续证明。由核的重建性质，$\operatorname{div}u=0$、$\operatorname{curl}u=\omega$ 且速度平均为 $m$。对光滑无散场，逐项计算有
$$
\operatorname{curl}\operatorname{div}(u\otimes u)=\operatorname{div}(u\,\omega),
\quad (\operatorname{div}(u\otimes u))_i=\sum_j\partial_j(u_i u_j).
$$
对本章的 $u$ 作空间平滑，则速度在每个紧时窗一致收敛、平滑涡量在时空 $L^1$ 收敛并一致有界，故两个乘积都在 $L^1$ 中收敛。于是同一恒等式在分布意义下成立。用 (14.2) 得 $F=\partial_tu+\operatorname{div}(u\otimes u)$ 的旋度为零，而 $F$ 的空间均值由 $m$ 恒定知为零。对每个非零 Fourier 模式 $k$，旋度为零意味着 $\widehat F(k)$ 平行于 $k$，因此存在零均值压力 $p$ 使 $F=-\nabla p$。具体地可取
$$
\widehat p(k)=-\sum_{i,j}\frac{k_i k_j}{|k|^2}\widehat{u_i u_j}(k)\quad(k\ne0),\qquad \widehat p(0)=0 :
$$
它满足 $-\Delta p=\sum_{i,j}\partial_i\partial_j(u_i u_j)$，而 $F+\nabla p$ 的旋度、散度、空间均值均为零，必在每个模式为零。乘子有界，故 $p$ 在有限时窗按空间 $L^2$ 定义是合法的。定理得证。

这个构造尚未使用不同自洽速度场的比较：仅靠紧性取出的子列是否总给出同一极限，要由[下一章](15_yudovich_uniqueness_via_transport_and_flow_stability.md)的非线性唯一性决定。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 设 $\omega_0=-A\cos(x+y)$，平均速度为 $m=(m_1,m_2)$。构造符合 (14.1) 的涡量、速度与粒子位置；核对漂移方向不能从涡量本身读出。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 证明 (14.3) 的右侧关于 $Y$ 的 Lipschitz 常数上界，并从保面积推导更有用的统一速度上界 $|m|+H\|K\|_1$。说明前一个界为什么不能代替后一个界来直接取极限。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 证明紧致度量空间上一列保同一有限 Borel 测度的自同胚，若一致收敛且逆有统一连续模，则极限是保测度的自同胚。另举例说明只有自同胚一致收敛时，极限可能不是单射（反例不要求保测度）。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 设两个保面积映射 $X,Y$ 的一致距离至多 $\delta$，$J$ 为连续核，连续模为 $\beta_J$。给两个卷积表达式 $\int K_1(x-X(b))\omega_0(b)\,db$ 与 $\int K_2(x-Y(b))\omega_0(b)\,db$ 写一个显式差值上界，只允许用两核各自到 $J$ 的 $L^1$ 距离及 $\beta_J(\delta)$。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 取定常速度 $u(x,y)=(a\sin y,b\sin x)$。求涡量，验证涡量输运方程，再直接求保证动量方程成立的零均值压力。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
