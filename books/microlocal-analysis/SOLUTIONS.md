# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由定义 1.8，对任意截断 $\chi$，
$$
\widehat{\chi\delta_p}(\xi)=\chi(p)e^{-ip\cdot\xi}.
$$
若考察点 $q\in\Omega$ 不等于 $p$，就用定义 1.1 后的构造取支撑在 $\Omega\setminus\{p\}$ 内的 $q$ 处截断。此时 $\chi(p)=0$，变换恒为零，因而 $q$ 处的所有方向都被排除。

若考察点是 $p$，则每个截断都满足 $\chi(p)=1$，变换的模恒为 $1$。给定 $\xi^0\ne0$，任何包含 $\xi^0$ 的开锥都包含 $r\xi^0$，其中 $r>0$。沿这些频率令 $r\to\infty$，定义 1.7 中 $N=1$ 的估计不可能成立。故
$$
\operatorname{WF}(\delta_p)=\{(p,\xi):\xi\in\mathbb R^n\setminus\{0\}\}.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 令 $g(t)=ta(t)$，则 $g\in C_c^\infty(\mathbb R)$，且在零点附近 $g(t)=t$。故 $g(0)=0$、$g'(0)=1$、$g''(0)=0$。对 $av=gH$ 用命题 1.5 证明中的两次分部积分公式，再对余下的积分做一次分部积分。由于 $g''(0)=0$，这次没有端点项，对 $\tau\ne0$ 有
$$
\widehat{av}(\tau)=\frac{1}{(i\tau)^2}
 +\frac{1}{(i\tau)^3}\int_0^\infty g'''(t)e^{-it\tau}\,dt.
$$
余项的模不超过 $|\tau|^{-3}\int_0^\infty |g'''(t)|\,dt$，这就证明了渐近式。由反三角不等式，对充分大的 $|\tau|$ 有 $|\widehat{av}(\tau)|\ge 1/(2|\tau|^2)$。任何包含一维非零方向的开锥都包含该方向的所有正倍数，故对任意零点处的截断，正负两个方向都不能满足 $N=3$ 的估计。

在非零点处，可把截断支撑选在同一个半轴上。局部化的结果是 $ta(t)$ 或零，命题 1.2 给出快降。由定义 1.8，
$$
\operatorname{WF}(v)=\{(0,\tau):\tau\in\mathbb R\setminus\{0\}\}.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 令 $q=(1,0)$，取正交矩阵
$$
R=\frac1{\sqrt2}
\begin{pmatrix}1&-1\\1&1\end{pmatrix},
\qquad y=R(x-q).
$$
则 $y_1=(x_1-x_2-1)/\sqrt2$，所以 $v(x)=u(y)$，其中 $u(y)=H(y_1)$。给定 $p$ 处的截断 $\chi$，令 $\psi(y)=\chi(q+R^{\mathsf T}y)$。支撑的紧性、光滑性以及在中心附近等于 $1$ 的性质都由这个可逆坐标变换保留，所以 $\chi$ 与 $R(p-q)$ 处的截断 $\psi$ 一一对应。

由 $x=q+R^{\mathsf T}y$、$|\det R|=1$，在定义 1.1 的积分里换元得
$$
\widehat{\chi v}(\xi)=e^{-iq\cdot\xi}\widehat{\psi u}(R\xi).
$$
$R$ 将包含 $\xi^0$ 的开锥一一映到包含 $R\xi^0$ 的开锥，且 $|R\xi|=|\xi|$。相位因子的模为 $1$，所以两个坐标中的锥内快降条件等价。按定义 1.8，$(p,\xi^0)\in\operatorname{WF}(v)$ 当且仅当 $(R(p-q),R\xi^0)\in\operatorname{WF}(u)$。

命题 1.10 要求新坐标的基点第一分量为零，频率第二分量为零且频率非零。换回去就是 $p_1-p_2=1$，以及 $\xi^0$ 为 $(1,-1)$ 的非零倍数。因此
$$
\operatorname{WF}(v)=
\{((p_1,p_2),\lambda(1,-1)):p_1-p_2=1,\ \lambda\in\mathbb R\setminus\{0\}\}.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 按定义 1.1，$\widehat{\chi v}(\xi)$ 是在正象限上的积分。由于 $\chi$ 及其各阶导数紧支撑，可以用 Fubini 定理交换积分次序。对 $\xi_1\xi_2\ne0$，先对第一变量 $s$、再对第二变量 $t$ 使用命题 1.5 证明中的一次分部积分公式，得到
$$
\begin{aligned}
(i\xi_1)(i\xi_2)\widehat{\chi v}(\xi)
={}&\chi(0,0)
 +\int_0^\infty \partial_1\chi(s,0)e^{-is\xi_1}\,ds\\
&+\int_0^\infty \partial_2\chi(0,t)e^{-it\xi_2}\,dt\\
&+\int_0^\infty\int_0^\infty
\partial_1\partial_2\chi(s,t)e^{-i(s\xi_1+t\xi_2)}\,dt\,ds.
\end{aligned}
$$
前两个单积分分别是光滑紧支撑函数乘 $H$ 后的一维变换。由命题 1.5，它们分别在 $|\xi_1|\to\infty$、$|\xi_2|\to\infty$ 时趋于零。对最后的双积分，再沿 $s$ 分部积分一次，其绝对值不超过
$$
\frac{1}{|\xi_1|}
\left(
\int_0^\infty|\partial_1\partial_2\chi(0,t)|\,dt+
\int_0^\infty\int_0^\infty|\partial_1^2\partial_2\chi(s,t)|\,dt\,ds
\right).
$$
括号内有限，故当 $\xi=r\omega$ 且 $\omega_1\omega_2\ne0$ 时，三项积分都随 $r\to+\infty$ 趋于零。剩下的正是 $\chi(0,0)=1$，所求极限成立。

现在任取 $\xi^0\ne0$ 和包含它的开锥 $\Gamma$。即使 $\xi^0$ 在坐标轴上，开性也允许把它的零分量稍微扰动，得到 $\Gamma$ 中一个两分量都非零的 $\omega$。由开锥的定义，$r\omega\in\Gamma$ 对所有 $r>0$ 成立。刚证出的极限给出对充分大的 $r$，
$$
|\widehat{\chi v}(r\omega)|\ge \frac{1}{2r^2|\omega_1\omega_2|}.
$$
这与锥内 $N=3$ 的估计矛盾。因为 $\chi$ 和 $\Gamma$ 都是任取的，定义 1.8 给出
$$
\{\xi^0:((0,0),\xi^0)\in\operatorname{WF}(v)\}
=\mathbb R^2\setminus\{0\}.
$$
这里并未沿坐标轴使用渐近式；轴上的方向之所以也在波前集中，是因为它的每个开锥都包含衰减不够快的非轴方向。

</div>
