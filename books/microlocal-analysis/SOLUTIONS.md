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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 取分点 $0,1$。在 $0$ 处，左右极限都是 $0$，所以没有导数原子；在 $1$ 处，右极限为 $0$，左极限为 $1$，跳量为 $-1$。逐段普通导数是 $g=\mathbf 1_{(0,1)}$，故由命题 2.3，
$$
Dr=\mathbf 1_{(0,1)}-\delta_1.
$$
这里 $g$ 在两个分点处的跳量依次为 $1,-1$，而 $h=0$。命题 2.5 给出
$$
\widehat r(\xi)=-\frac{e^{-i\xi}}{i\xi}
+\frac{1-e^{-i\xi}}{(i\xi)^2}\qquad(\xi\ne0).
$$
零频率上，$\widehat r(0)=\int_0^1 x\,dx=1/2$。余项界的常数为 $C_r=2$。因为 $|1-e^{-i\xi}|=2|\sin(\xi/2)|$，界恰在 $\xi=(2n+1)\pi$（$n\in\mathbb Z$）上取等号。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由命题 2.3，$Df=g+\sum_k J_k\delta_{a_k}$。其中 $g=f'_{\mathrm{pw}}$ 满足分段 $C^1$ 条件，再用命题 2.3 得 $Dg=h+\sum_kK_k\delta_{a_k}$。而定义 2.2 给出 $\langle D\delta_{a_k},\varphi\rangle=-\varphi'(a_k)$。所以
$$
\langle D^2 f,\varphi\rangle
=\int_{\mathbb R} h(x)\varphi(x)\,dx
+\sum_k K_k\varphi(a_k)-\sum_k J_k\varphi'(a_k).
$$
取 $0\le\rho\le1$，$\rho\in C_c^\infty((-1,1))$，在零附近恒为 $1$。令
$$
\varphi_\varepsilon(x)=\rho\!\left(\frac{x-a_j}{\varepsilon}\right),
\qquad
\psi_\varepsilon(x)=-(x-a_j)\rho\!\left(\frac{x-a_j}{\varepsilon}\right).
$$
当 $\varepsilon$ 足够小时，两支测试函数在其他分点附近都为零。在 $a_j$ 处，$\varphi_\varepsilon$ 的值和导数分别是 $1,0$，而 $\psi_\varepsilon$ 的值和导数分别是 $0,-1$。因此两次测试的点项分别是 $K_j,J_j$。积分项分别至多为 $2\varepsilon\|h\|_\infty$ 和 $2\varepsilon^2\|h\|_\infty$，因为支撑长度不超过 $2\varepsilon$，且第二支测试函数的模不超过 $\varepsilon$。取 $\varepsilon\downarrow0$ 即得两个极限。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** $v$ 在 $0$ 处两侧极限均为零，在 $1$ 附近恒为零，故依命题 2.3，$Dv$ 没有原子项。但 $v$ 在 $0$ 的右邻域等于 $x$，在左邻域等于零，故 $g=v'_{\mathrm{pw}}$ 在 $0$ 处有跳量 $1$。在分点 $1$ 处，$g$ 没有跳跃。命题 2.5 因而给出
$$
(i\xi)^2\widehat v(\xi)=1+\widehat h(\xi)\qquad(\xi\ne0),
\qquad h=v''_{\mathrm{pw}}.
$$
在 $(0,1)$ 上，$h=2\chi'+x\chi''$。它在 $0$ 的右邻域为零，因为那里 $\chi$ 恒为 $1$；在 $1$ 的左邻域也为零，因为那里 $\chi$ 恒为零。因此把 $h$ 在段外取零，得到的是光滑紧支撑函数。普通积分分部没有端点项，给出 $i\xi\widehat h(\xi)=\widehat{h'}(\xi)$。由此
$$
\left|(i\xi)^2\widehat v(\xi)-1\right|
\le \frac{\displaystyle\int_0^1 |3\chi''(x)+x\chi'''(x)|\,dx}{|\xi|}
\qquad(\xi\ne0).
$$
右侧趋于零。窗的因子 $x$ 消去了值的跳跃，却留下了斜率的跳跃。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 记 $L=b-a>0$。命题 2.5 中的首阶分子为
$$
S(\xi)=e^{-ia\xi}\bigl(A+B e^{-iL\xi}\bigr).
$$
由于 $B\ne0$，它为零等价于 $e^{-iL\xi}=-A/B$。左侧随实数 $\xi$ 走遍单位圆，故有解当且仅当 $|A|=|B|$。在有解时，取任意实数 $\theta$ 满足 $e^{-i\theta}=-A/B$，所有解就是 $\xi=(\theta+2\pi n)/L$，$n\in\mathbb Z$。在其中的非零频率上，命题 2.5 只保证 $|\widehat f(\xi)|\le C_f/|\xi|^2$，不保证变换为零。

若 $d=\big||A|-|B|\big|>0$，反三角不等式给出 $|S(\xi)|\ge d$。再用命题 2.5 的余项界，得到
$$
|\widehat f(\xi)|\ge\frac{d}{|\xi|}-\frac{C_f}{|\xi|^2}
\ge\frac{d}{2|\xi|}
\qquad\left(|\xi|\ge\max\{1,2C_f/d\}\right).
$$

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 写 $S(\xi)=\sum_jJ_j e^{-ia_j\xi}$，并记 $M=\sum_j|J_j|$。由命题 2.5，对 $T>0$ 和 $\xi\in[T,2T]$，
$$
i\xi\widehat f(\xi)=S(\xi)+E(\xi),
\qquad |S(\xi)|\le M,\qquad |E(\xi)|\le C_f/T.
$$
展开模平方可知，$|\xi\widehat f(\xi)|^2$ 与 $|S(\xi)|^2$ 的差的绝对值至多为 $2MC_f/T+C_f^2/T^2$。因此两者在 $[T,2T]$ 上的平均值之差趋于零。

将 $|S(\xi)|^2$ 展开，得到
$$
|S(\xi)|^2=\sum_j|J_j|^2+
\sum_{j\ne k}J_j\overline{J_k}\,e^{-i(a_j-a_k)\xi}.
$$
各分点互异。对 $j\ne k$，直接积分指数函数，得到
$$
\left|\frac1T\int_T^{2T}e^{-i(a_j-a_k)\xi}\,d\xi\right|
\le\frac{2}{T|a_j-a_k|}\longrightarrow0.
$$
非对角项只有有限多个，故平均后只留下 $\sum_j|J_j|^2$。

若 $\widehat f(\xi)=o(\xi^{-1})$ 当 $\xi\to+\infty$，则 $|\xi\widehat f(\xi)|^2$ 在整个 $[T,2T]$ 上一致趋于零，其平均极限也为零。因此 $\sum_j|J_j|^2=0$，每个跳量都为零。反之，若所有跳量为零，命题 2.5 给出 $|\widehat f(\xi)|\le C_f/\xi^2$，从而有要求的小量估计。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 分点是 $-1$。在它的左边，$f'(x)=2(x+1)+4$；在它的右边，$f'(x)=2(x+1)$。因此 $[f']_{-1}=0-4=-4$。由于 $f$ 连续，按命题 3.2 的乘积跳量公式，
$$
[(\chi f)']_{-1}=\chi(-1)[f']_{-1}=-2.
$$
两侧分别是光滑窗与多项式的积，光滑到各闭段的端点，且乘积紧支撑，故满足命题 3.3。由（3.3），
$$
\widehat{\chi f}(\xi)
 =\frac{-2e^{i\xi}}{(i\xi)^2}+O(|\xi|^{-3})
 =\frac{2e^{i\xi}}{\xi^2}+O(|\xi|^{-3}).
$$
将等式乘以 $|\xi|^2$，余项趋于零，而主项的模恒为 $2$。由反三角不等式，正、负两个方向的所求极限都是 $2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 对 $\xi\ne0$，在 $[-2,1]$ 上分部积分：
$$
\widehat u(\xi)
=-\frac{9e^{-i\xi}}{i\xi}
 +\frac1{i\xi}\int_{-2}^1 2(x+2)e^{-ix\xi}\,dx.
$$
左端的边界项为零，因为 $p(-2)=0$；右端的系数是 $-9$，对应着从 $9$ 跳到 $0$。再对积分分部积分一次，
$$
\int_{-2}^1 2(x+2)e^{-ix\xi}\,dx
=-\frac{6e^{-i\xi}}{i\xi}
 +\frac{2}{i\xi}\int_{-2}^1 e^{-ix\xi}\,dx.
$$
右边的模不超过 $12/|\xi|$，故
$$
\widehat u(\xi)=-\frac{9e^{-i\xi}}{i\xi}+O(|\xi|^{-2}).
$$
改用光滑窗时，$\chi p$ 的零延拓属于 $C_c^\infty(\mathbb R)$，因为窗的支撑与两个区间端点都隔了一段距离。由（3.5），其变换在两个方向上都快速衰减。硬截取所得的一阶项来自新造的右端跳点，而不是多项式本身。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 在 $a$ 左边，$g$ 恒为零；在右边，$g(x)=(x-a)\chi(x)$，所以
$$
g'(x)=\chi(x)+(x-a)\chi'(x),\qquad
g''(x)=2\chi'(x)+(x-a)\chi''(x).
$$
取两侧极限，得 $[g']_a=\chi(a)=0$，而 $[g''_{\mathrm{pw}}]_a=2\beta$。两侧均光滑到闭段端点，且 $g$ 紧支撑，故（3.4）适用，给出
$$
\widehat g(\xi)=\frac{2\beta e^{-ia\xi}}{(i\xi)^3}+o(|\xi|^{-3}).
$$
由于 $\beta\ne0$，$|\xi|^3|\widehat g(\xi)|\to 2|\beta|$，所以两个方向都不快速衰减。窗在角点上取零，消掉的是二阶项，并没有消掉所有阶的痕迹。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 在 $0$ 的一个邻域内，$g=f$。左侧的各阶导数均为零，右侧有
$$
g'(x)=1+\tfrac52 x^{3/2},\qquad
g''(x)=\tfrac{15}{4}x^{1/2},\qquad
g'''(x)=\tfrac{15}{8}x^{-1/2}.
$$
二阶导数在右侧有连续的端点值 $0$。尽管三阶导数无界，它在任意有限的右邻域内可积，而且
$$
\tfrac{15}{4}x^{1/2}=\int_0^x \tfrac{15}{8}t^{-1/2}\,dt.
$$
因此二阶导数绝对连续到右端点 $0$。离开这个邻域，$g$ 在两侧都光滑。在各侧闭段上拼接这些区间时，二阶导数在接合处连续，因而仍能用其导数的积分恢复，仍绝对连续。再加上 $g$ 连续且紧支撑，命题 3.3 的条件全部满足。

此处 $[g']_0=1$，$[g''_{\mathrm{pw}}]_0=0$，没有其他分点。由（3.4），
$$
\widehat g(\xi)=\frac{1}{(i\xi)^2}+o(|\xi|^{-3}).
$$
余项能小到 $o(|\xi|^{-3})$，不是因为三阶导数有界，而是因为片内三阶导数可积，并且二阶导数没有跳量。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 由（3.1），对 $\xi>0$，
$$
(i\xi)^2\widehat g(\xi)e^{ib\xi}
=\sum_{a\in A} c_a e^{i(b-a)\xi}+\widehat h(\xi)e^{ib\xi}.
$$
若 $b=a$，相应的指数在 $[T,2T]$ 上恒为 $1$，平均值就是 $1$。若 $b\ne a$，直接积分可得
$$
\left|\frac1T\int_T^{2T}e^{i(b-a)\xi}\,d\xi\right|
\le \frac{2}{T|b-a|}\longrightarrow0.
$$
余项的平均值绝对值不超过 $\sup_{\xi\in[T,2T]}|\widehat h(\xi)|$。命题 3.2 中的 $h$ 可积，因此这个上界趋于零。所求极限在 $b\in A$ 时等于 $c_b$，在 $b\notin A$ 时等于零。

若 $\widehat g(\xi)=o(\xi^{-2})$ 在正向成立，则 $(i\xi)^2\widehat g(\xi)\to0$，从而这些平均值都趋于零。逐一取 $b=a$，得到所有 $c_a=0$。反过来，若所有 $c_a=0$，（3.1）只剩 $o(|\xi|^{-2})$ 的余项，当然也在正向成立。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**解 4.1。** 对测试函数 $\phi$，由分布乘法和求导的定义，
$$
\langle aD_j\delta_p,\phi\rangle
=-\partial_j(a\phi)(p)
=-a(p)\partial_j\phi(p)-(\partial_j a)(p)\phi(p).
$$
故 $aD_j\delta_p=a(p)D_j\delta_p-(\partial_j a)(p)\delta_p$，其 Fourier 变换为
$$
e^{-ip\cdot\xi}\bigl(i\xi_j a(p)-(\partial_j a)(p)\bigr).
$$
取 $a(x)=x_j-p_j$，则 $a(p)=0$，但乘积等于 $-\delta_p$。要判定分布是否为零，取一扇在 $p$ 附近恒为 $1$ 的截断 $\rho$，分别用 $\phi=\rho$ 和 $\phi=(x_j-p_j)\rho$ 测试。如果分布为零，则 $(\partial_j a)(p)=0$ 与 $a(p)=0$；反之这两个条件由公式直接使其为零。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**解 4.2。** 写 $K_0=\operatorname{supp}T$、$K_\rho=\operatorname{supp}\rho$。$x$ 变动时，$\rho(x-y)$ 关于 $x$ 的差商及其在 $y$ 上任意固定有限阶导数，都在固定的 $y$ 紧集上一致趋向对应导数。由命题 4.2 可把 $x$ 导数反复传入配对，得
$$
\partial_x^\alpha v(x)=\langle T_y,\partial_x^\alpha\rho(x-y)\rangle.
$$
若 $x\notin K_0+K_\rho$，则 $x-K_0$ 与 $K_\rho$ 不交；两者紧，若均非空便有正距离，于是 $y\mapsto\rho(x-y)$ 在 $K_0$ 附近为零，故 $v(x)=0$。若 $T$ 或 $\rho$ 恒零，结论直接成立。所以 $v$ 光滑且有题述的紧支撑界。

取一扇在 $K_0$ 附近为 $1$ 的紧支撑窗 $\theta(y)$。对 $\theta(y)\rho(x-y)$，全部有贡献的 $x$ 留在紧集 $\operatorname{supp}\theta+K_\rho$ 内。可选一个包含它的闭箱，为这个有界 $x$ 积分作 Riemann 和。带有 $e^{-ix\cdot\xi}$ 的被积函数及其有限阶 $y$ 导数在相应的两个紧变量中连续，因此积分的 Riemann 和在命题 4.2 需要的有限阶估计下收敛，可以交换积分与配对。换 $z=x-y$ 后得到
$$
\widehat v(\xi)
=\left\langle T_y,\int_{\mathbb R^n}\rho(x-y)e^{-ix\cdot\xi}\,dx\right\rangle
=\left\langle T_y,e^{-iy\cdot\xi}\widehat\rho(\xi)\right\rangle
=\widehat T(\xi)\widehat\rho(\xi).
$$

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**解 4.3。** $\widehat T$ 光滑且在某个有界闭球之外为零，因此全方向快降。定理 4.6 表明 $T$ 由紧支撑光滑函数
$$
v(x)=(2\pi)^{-n}\int_{\mathbb R^n}\widehat T(\xi)e^{ix\cdot\xi}\,d\xi
$$
表示。对任意 $p\in\mathbb R^n$，令
$$
G_p(z)=(2\pi)^{-n}\int\widehat T(\xi)e^{ip\cdot\xi}e^{iz\xi_1}\,d\xi,\qquad z\in\mathbb C.
$$
积分中的 $\xi$ 限制在同一个有界集内，所以在每个有界 $z$ 区域内，被积函数及其各 $z$ 导数都由常数倍的 $|\widehat T(\xi)|$ 控制。可在积分下作复微分，故 $G_p$ 为整函数。对实数 $t$，$G_p(t)=v(p+t e_1)$。因 $v$ 紧支撑，当实数 $t$ 足够大时右端恒为零，由一元复函数恒等定理（《复分析》第五章），$G_p$ 恒零。取 $t=0$ 给出 $v(p)=0$，而 $p$ 任意，所以 $T=0$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**解 4.4。** 对每个测试函数 $\phi$，
$$
\langle T_h,\phi\rangle=\frac{\phi(h e_j)-\phi(0)}h\longrightarrow
\partial_j\phi(0)=\langle-D_j\delta_0,\phi\rangle .
$$
另一方面，$\widehat{T_h}(\xi)=(e^{-ih\xi_j}-1)/h$，极限分布的变换为 $-i\xi_j$。对实数 $s$ 指数函数的 Taylor 余项满足 $|e^{-is}-1+is|\le s^2/2$（二阶导数绝对值为 $1$），所以
$$
|\widehat{T_h}(\xi)+i\xi_j|\le \frac{|h|}{2}|\xi_j|^2 .
$$
右端在任一固定有界频率集上趋零。可是对固定 $h\ne0$，$\widehat{T_h}$ 的模全局不超过 $2/|h|$，而 $|-i\xi_j|$ 不有界；两者之差的上确界已经是无穷大，所以不能全局一致收敛。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**解 4.5。** 由给定界，$(1+|\xi|)^k|\widehat T(\xi)|\le C(1+|\xi|)^{-n-\varepsilon}$ 可积。因此反演积分
$$
v(x)=(2\pi)^{-n}\int\widehat T(\xi)e^{ix\cdot\xi}\,d\xi
$$
绝对收敛，且可在积分下至多求 $k$ 阶导数，各导数由支配收敛连续。对测试函数与这个积分用 Fubini，定理 4.6 的配对公式给出 $\langle T,\phi\rangle=\int v\phi$，故 $v$ 是所需的 $C^k$ 代表。

在一维取在 $0$ 附近恒为 $1$ 的 $\chi\in C_c^\infty(\mathbb R)$，记 $b(x)=x^k\chi(x)$、$T=Hb$。对 $k=0$，$b=\chi$，这就是窗截取的 $H$。在正半轴进行 $k+1$ 次分部积分；由于 $b^{(j)}(0)=0$ 对 $j<k$ 成立而 $b^{(k)}(0)=k!$，得到对 $\xi\ne0$，
$$
\widehat T(\xi)=\frac{k!}{(i\xi)^{k+1}}
+\frac1{(i\xi)^{k+1}}\int_0^\infty b^{(k+1)}(x)e^{-ix\xi}\,dx .
$$
余项中的导数可积，故无穷远处有 $O(|\xi|^{-k-1})$，有界频率处由 $T$ 的 $L^1$ 范数控制。这正满足 $n=1$、$\varepsilon=0$ 时的界。但若 $T$ 有 $C^k$ 代表，该代表在原点左侧必须逐点等于 $0$、在右侧充分近处等于 $x^k$，因为两侧都是连续函数且分布相同。它的 $k$ 阶导数就会从 $0$ 跳到 $k!$（$k=0$ 时是函数值本身），与连续性矛盾。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**解 5.1。** 对原点处的任意截断 $\chi$，记 $b(x)=x\chi(x)$。则 $b(0)=0$、$b'(0)=1$。在正半轴作两次分部积分得到
$$
\widehat{\chi xH}(\xi)
=\frac1{(i\xi)^2}
+\frac1{(i\xi)^2}\int_0^\infty b''(x)e^{-ix\xi}\,dx.
$$
由于 $b''$ 在原点附近为零，它在正半轴的限制零延拓后是光滑紧支撑函数，故后面的积分由命题 1.2 至少为 $O(|\xi|^{-1})$。因此对充分大的正、负 $\xi$，$|\widehat{\chi xH}(\xi)|\ge \tfrac12|\xi|^{-2}$。任一截断都如此，故原点的两个方向都在波前集中。

对第二个函数，$a(x)=e^{-1/x^2}$ 在 $x\ne0$ 时的各阶导数都是某个 $1/x$ 的多项式乘以 $e^{-1/x^2}$。每个这样的表达式在 $x\to0$ 时都趋零，且除以 $x$ 后也趋零。以这些极限逐阶检验差商，得 $a$ 在原点光滑且各阶导数均为零。函数 $aH$ 左侧恒零、右侧等于 $a$；由同样的逐阶差商论证，两侧在原点以各阶零导数接起来，所以它在整个实线上光滑，由定理 5.4 的光滑情形，波前集为空。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**解 5.2。** $T$ 的支撑包含于 $\{p\}$，故其他基点处没有波前方向。每扇在 $p$ 附近恒为 $1$ 的窗都满足 $\chi T=T$，由定理 4.3，其变换是 $e^{-ip\cdot\xi}P(i\xi)$。令 $Q_m(\xi)$ 为 $P(i\xi)$ 中非零的最高次齐次部分，次数为 $m\ge0$。在任何非空开锥中都可选 $\eta$ 使 $Q_m(\eta)\ne0$；否则这个多项式在某个开球上恒零，在球心的有限 Taylor 展开就迫使它是零多项式。沿 $\xi=r\eta$ 有
$$
r^{-m}P(ir\eta)\longrightarrow Q_m(\eta).
$$
相位因子的模为 $1$，所以沿这条射线，变换的模对充分大的 $r$ 至少为 $c r^m$，其中 $c>0$。任一开锥都因此不快降，任一局部窗也一样，得到 $\operatorname{WF}(T)=\{(p,\xi):\xi\ne0\}$。

对 $D_1\delta_p$，变换是 $i\xi_1e^{-ip\cdot\xi}$，在 $\{\xi=r e_2:r>0\}$ 上恒为零。但含这条射线的每个开锥都有 $\xi_1\ne0$ 的方向，沿这种方向变换线性增长，所以单条射线的消失不能排除它所代表的波前方向。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**解 5.3。** 定义中的两次共轭使配对仍对 $\phi$ 线性，而配对估计不变，故 $\overline u$ 是分布。取实值截断 $\chi$，则
$$
\widehat{\chi\overline u}(\xi)
=\overline{\langle u,\chi(x)e^{ix\cdot\xi}\rangle}
=\overline{\widehat{\chi u}(-\xi)} .
$$
因而左边在 $\Gamma$ 内快降，当且仅当同一扇窗给出的 $\widehat{\chi u}$ 在反射锥 $-\Gamma$ 内快降。对所有可选窗和锥按定义 1.8 判定，就得到所求的波前集等式。若 $u=\overline u$，等式说明每个基点的频率集合关于取负不变。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**解 5.4。** 命题 5.5 给出 $\operatorname{WF}(Du)\subseteq\operatorname{WF}(u)$，且在 $p$ 外二者均光滑。反过来，若 $(p,\xi^0)$ 被 $Du$ 的某一扇窗和锥排除，取支撑留在该窗恒等于 $1$ 的位置邻域内的截断 $a$。由推论 5.2，$\widehat{aDu}$ 在一个仍含 $\xi^0$ 的较小锥内快降。分布乘积规则可由测试配对验证：
$$
D(au)=aDu+a'u.
$$
因为 $a'$ 在 $p$ 附近为零，它的支撑只落在 $u$ 光滑的区域内，所以 $a'u$ 由紧支撑光滑函数表示，其变换在全空间快降。由定理 4.3，
$$
i\xi\,\widehat{au}(\xi)=\widehat{aDu}(\xi)+\widehat{a'u}(\xi).
$$
在较小锥内且 $|\xi|\ge1$ 时除以 $i\xi$，仍得到任意阶的衰减；有界频率由 $\widehat{au}$ 的多项式界控制。故 $(p,\xi^0)$ 也被 $u$ 排除，给出反向包含。

在二维令 $\langle u,\phi\rangle=\int_{\mathbb R}\phi(x_1,0)\,dx_1$。由例 5.6，这条线的所有非零法向都在 $\operatorname{WF}(u)$。但 $\langle D_1u,\phi\rangle=-\int_{\mathbb R}\partial_1\phi(x_1,0)\,dx_1=0$，因为被积项是紧支撑函数沿切向的导数，所以 $\operatorname{WF}(D_1u)=\varnothing$。反向包含在此失效。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**解 5.5。** 记 $T_1=\delta(x_1)$、$T_2=\delta(x_2)$。由例 5.6 的面密度计算，$T_1$ 的波前是 $x_1=0$ 上沿第一坐标的所有非零频率，$T_2$ 的波前是 $x_2=0$ 上沿第二坐标的所有非零频率。命题 5.5 给出和的波前包含于这两者之并，故原点没有斜向频率。离开原点而仍在某一轴上时，另一分布在邻域内为零，由局部性，相应的全部法向仍在波前集中。

在原点，任取截断 $\chi$。令 $a(t)=\chi(0,t)$、$b(t)=\chi(t,0)$，则
$$
\widehat{\chi T}(\xi_1,\xi_2)=\widehat a(\xi_2)+\widehat b(\xi_1).
$$
$a$ 在零点附近为 $1$，故不恒零；由定理 4.6 取固定 $\eta$ 使 $\widehat a(\eta)\ne0$。取 $(\xi_1,\xi_2)=(\tau,\eta)$，令 $\tau$ 沿任一符号趋于无穷，则 $\widehat b(\tau)\to0$，而 $\widehat a(\eta)$ 不变，所以和的模不趋于零。频率的单位方向趋向相应符号的第一坐标方向，终将进入含它的任一开锥。于是这个法向不能被任何窗排除。交换两坐标作相同论证得到第二坐标的两个法向也未抵消。因此精确的集合为
$$
\left\{\big((0,x_2),(\tau,0)\big):x_2\in\mathbb R,\ \tau\ne0\right\}
\ \cup\
\left\{\big((x_1,0),(0,\tau)\big):x_1\in\mathbb R,\ \tau\ne0\right\}.
$$

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** 把仿射函数代进相位，得
$$
\widehat{T_{a,\varphi}}(\xi,\tau)=e^{-ic\tau}\widehat a(\xi+\tau b).
$$
若 $\int a=0$，则沿 $\xi=-\tau b$ 恰为零；但 Fourier 反演保证有某个 $\eta$ 满足 $\widehat a(\eta)\ne0$，否则 $a$ 恒零。令 $\xi=\eta-\tau b$，让 $\tau$ 分别向正、负无穷，得到两列频率趋向两个余法向，变换的模始终等于 $|\widehat a(\eta)|$。对任一局部窗，公式只需把 $a$ 改为 $A(x)=a(x)\chi(x,b\cdot x+c)$。只要取窗的点在支撑上，且窗在该点附近恒为 $1$，$A$ 仍不恒为零；改选使 $\widehat A(\eta)\ne0$ 的 $\eta$ 即能重复论证，即使 $\widehat A(0)=0$ 也一样。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 两点都在上半圆内，可在各自附近写成 $\varphi(x)=\sqrt{R^2-x^2}$。弧长因子是 $\sqrt{1+|\varphi'(x)|^2}$，在所选邻域内光滑且正，所以定理 6.3 给出全部非零余法向。因 $\varphi'(x)=-x/\sqrt{R^2-x^2}$，在 $x=0$ 时它等于零，故频率是 $(0,\lambda)$，与水平切向 $(1,0)$ 配对为零；在 $x=R/\sqrt2$ 时它等于 $-1$，故频率是 $(\lambda,\lambda)$，与 $(1,-1)$ 配对为零。两处 $\lambda$ 均可取任意非零实数。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** $a(0)=0$，但每个零点邻域内都有 $a$ 不为零的点，故 $0\in\operatorname{supp}a$。又 $\varphi'(0)=0$，由定理 6.3 得 $(0,\lambda)$（$\lambda\ne0$）全在原点的波前中。取 $\chi$ 关于 $x$ 为偶函数，在 $\xi=0$ 时有
$$
\widehat{\chi T_{a,\varphi}}(0,\tau)=\int_{\mathbb R}x\chi(x,x^2)e^{-i\tau x^2}\,dx.
$$
被积函数紧支撑且为奇函数，所以该值对每个 $\tau$ 都为零。这与波前计算不冲突：快降必须对整个开锥一致，而不仅是对中心射线。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 对固定 $x$ 写 $s=y-\varphi(x)$。在一维，对 $s_+^j$ 做一次分布求导得到 $j s_+^{j-1}$（$j\ge1$，$s_+^0$ 在这里表示 $\mathbf 1_{\{s>0\}}$）：在正半轴分部积分，边界项是 $0^j$ 乘上测试函数在零点的值，故为零。按 $y$ 求 $k$ 次导数，迭代此式并对 $x$ 积分，得 $\partial_y^k (y-\varphi(x))_+^k=k!\mathbf 1_{\{y>\varphi(x)\}}$。由命题 5.5 和命题 6.5，全部余法向必须在原函数波前中。

反过来，图形外此函数分片光滑；在图形附近，沿命题 6.5 的同一代换得到内积分振幅 $s^k\chi(x,s+\varphi(x))$。$s$ 在固定有界区间，振幅的 $x$ 导数界仍可一致选择，所以非余法向上的任意次衰减不受影响。两边合并，精确得到图形的全部非零余法向。提高 $k$ 改变普通光滑程度，但没有抹掉波前方向。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** $X$ 的系数散度为 $\partial_x 1+\partial_y\varphi'(x)=0$。按分布乘法、导数的定义，
$$
\langle XT_{a,\varphi},f\rangle
=-\int a(x)\{\partial_x f(x,\varphi(x))+\varphi'(x)\partial_y f(x,\varphi(x))\}\,dx
=-\int a(x)\frac{d}{dx} f(x,\varphi(x))\,dx .
$$
测试函数沿图形的限制在参数域内紧支撑，分部积分得到 $XT_{a,\varphi}=T_{a',\varphi}$。若 $a=1$，导数为零，没有波前方向；若 $a=x^2$，$a'=2x$ 虽在原点为零，原点仍在 $a'$ 的支撑内。故后一情形在 $(0,\varphi(0))$ 有 $\lambda(-\varphi'(0),1)$（$\lambda\ne0$）全体方向。所谓沿切向，不等于一律把密度抹掉：它还可以沿曲线真正改变密度。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 完整符号为 $p(\xi,\tau)=1-\xi^2-2\tau^2$，在椭圆 $\xi^2+2\tau^2=1$ 上为零。最高次项 $-(\xi^2+2\tau^2)$ 只在零频率为零，所以没有非零特征方向。当 $r=|(\xi,\tau)|\ge2$ 时，
$$
|p(\xi,\tau)|=\xi^2+2\tau^2-1\ge r^2-1\ge3r^2/4 .
$$
有限频率处的零不妨碍高频衰减。按定理 7.3，两者波前集相同；若 $Pu$ 光滑，它的波前集为空，定理 5.4 使 $u$ 也光滑。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 定理 6.3 给出每个波前向量形如 $\lambda(-\nabla\varphi(x),1)$，其 $y$ 频率分量 $\lambda$ 非零。对 $P=\partial_y$，最高次符号为 $i\tau$，这些方向全部椭圆。定理 7.3 给出它们也都在 $\operatorname{WF}(\partial_y T_{a,\varphi})$ 中；同一定理的第一包含排除新增方向。因此 $\operatorname{WF}(\partial_y T_{a,\varphi})=\operatorname{WF}(T_{a,\varphi})$。反例是 $T_{1,0}$：它的法向是 $(0,\lambda)$，是任一切向坐标导数的特征方向。沿该坐标积分一个紧支撑导数为零，所以切向导数实际为零。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 常数系数给
$$
\langle(\partial_t+c\partial_x)w,f\rangle
=-\int_0^\infty\frac{d}{dt}f(t,ct)\,dt=f(0,0).
$$
在 $t<0$ 或离半直线的任意点附近，$w=0$，所以没有波前；在 $t>0$ 的半直线上，$w$ 局部是密度为一的完整直线分布，定理 6.3 给出 $\lambda(-c,1)$（$\lambda\ne0$）的全部方向。在原点，右端 $\delta_{(0,0)}$ 的任何见证窗口截取后 Fourier 变换恒为 $1$，故在每个非零方向都不快降。由定理 7.3 的第一包含，这些方向也全在 $w$ 的波前集。半直线的开段只有横穿直线的奇性，截断的端点却给出了真正的点源。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 记 $u_+=\mathbf 1_{\{x>ct\}}$、$u_-=\mathbf 1_{\{x>-ct\}}$。第七章例题给 $(\partial_t+c\partial_x)u_+=0$；把 $c$ 改成 $-c$ 得 $(\partial_t-c\partial_x)u_-=0$。两个常系数因子交换，乘积为 $\partial_t^2-c^2\partial_x^2$，所以它消去两项，也消去 $u$。由命题 6.5，在交点两项的余法向集合分别为
$$
\{\lambda(-c,1):\lambda\ne0\},\qquad
\{\lambda(c,1):\lambda\ne0\}.
$$
由于 $c>0$，两集合不交。命题 5.5 的加法包含说明两集合的并已包住全部波前。对其中任一方向，恰有一项奇异；若和在该方向无奇性，利用这项等于和减去另一项，再应用同一个加法包含，会推出这项也无奇性，矛盾。故并集中的每个方向都保留。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 它们都是平直图形 $y=0$ 的密度，分别为 $1$ 与 $x$；两者的支撑都是整个参数实轴，所以由定理 6.3，它们在每个 $(x,0)$ 处都有 $(0,\tau)$（$\tau\ne0$），其余基点无波前。$P=\partial_x$ 的特征集合由 $\xi=0$ 给出，确实包含这两项的全部波前方向。用式（6.1）在 $x$ 上分部积分，得 $Pu_1=0$ 而 $Pu_2=u_1$。所以同一种特征方向上，奇性可能消失，也可能完整保留；仅凭最高次符号为零不能决定是哪一种。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 频率因子的第 $j$ 阶导数可写成 $P_j(\xi)(1+\xi^2)^{-1/2-j}$，其中 $P_0=1$，$P_{j+1}=(1+\xi^2)P'_j-(2j+1)\xi P_j$。归纳得 $\deg P_j\le j$，于是该导数由 $C_j\langle\xi\rangle^{-1-j}$ 控制。各阶 $x$ 导数只有 $\chi$ 的导数，保持有界和共同紧支撑。因此这是阶数 $-1$ 的符号，用命题 8.1 取 $s=0$，得到 $\|Au\|_{H^1}\le C\|u\|_2$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 乘 $1+\xi^2$ 对应 $1-\partial_x^2$，所以 $Au=\chi(\delta_b-\partial_x^2\delta_b)$。当 $b$ 不在 $\operatorname{supp}\chi$ 中时，$\chi$ 在 $b$ 邻域恒零，输出为零，波前为空。当 $\chi$ 在 $b$ 邻域恒一时，它不改变这个点支撑分布，输出的变换为 $(1+\xi^2)e^{-ib\xi}$。任何在 $b$ 附近等于一的窗都保持输出不变，正负两方向的变换都不快降，波前恰是 $\{(b,\xi):\xi\ne0\}$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 写 $D=-i\partial_x$，则 $A=\chi D$。乘积求导给 $D(bu)=bDu-ib'u$，所以 $[A,b]u=-i\chi b'u$，对分布也成立。原来作用在 $u$ 上的唯一一阶项 $b\chi Du$ 在两个乘法次序中完全相消。剩下的是零阶乘法；若系数 $\chi b'$ 恒零，交换子就是零。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 直接积分得
$$
\int_{\mathbb R}\tfrac12e^{-|x|}e^{-ix\xi}\,dx
=\tfrac12\left(\frac1{1+i\xi}+\frac1{1-i\xi}\right)=\frac1{1+\xi^2}.
$$
故 $A\delta_b(x)=\chi(x)e^{-|x-b|}/2$。它在 $b$ 的邻域处处非零，所以支撑不会只剩 $\{b\}$；但离开 $b$ 是光滑的。函数 $e^{-|x-b|}/2$ 的一阶导数在 $b$ 处跳了 $-1$，应用 $1-\partial_x^2$ 得到 $\delta_b$，对有 $\chi$ 的版本则至多再加光滑项。微分不添波前，故输出在 $b$ 的正负两方向都须已有奇性；与 (8.5) 合起来恰等于 $\operatorname{WF}(\delta_b)$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 紧支撑分布的 $\widehat u$ 至多多项式增长，所以 $e^{-|\xi|^2}\widehat u(\xi)$ 乘任何有限次的 $|\xi|$ 幂都绝对可积。式 (8.2) 可逐阶作 $x$ 导数；导数打在 $\chi$ 上不影响可积性，打在平面波上只增一个有界阶数的频率幂。因此输出光滑且支撑在 $\operatorname{supp}\chi$ 内。式 (8.5) 只说不会新增输入没有的波前；这里用全方向的任意次下降排除了输入原有的波前。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $F$ 的 Jacobian 行列式为一，由测试配对可写 $\langle F^*u,\phi\rangle=\int \phi(x_1,-x_1^2)\,dx_1$，支撑是整个图形 $x_2=-x_1^2$。原分布的波前只在 $y_2=0$，方向为 $\lambda(0,1)$，$\lambda\ne0$；乘 $DF(x)^{\mathsf T}$ 得 $\lambda(2x_1,1)$。图形定义函数 $x_2+x_1^2$ 的微分也是 $(2x_1,1)$；第六章的非消失图形密度给完全相同的余法向。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 流为 $\Phi_t(y)=(e^t y_1,e^{-t}y_2)$。由 $\delta(e^{-t}x_1-1)=e^t\delta(x_1-e^t)$，得到 $u(t,x)=e^t\delta(x_1-e^t)$；因子来自在 $x_1$ 上对点质量测试，并非对普通函数再乘 Jacobian。空间波前是在 $x_1=e^t$ 的全部 $\xi=(\lambda,0)$，其中 $\lambda\ne0$。时空再加 $\tau=-e^t\lambda$，所以时空余法向为 $\lambda(-e^t,1,0)$，也就是断面 $x_1-e^t=0$ 的微分。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 剪切流 $\Phi_t(y)=(y_1+t y_2,y_2)$，故 $u(t,x)=1_{\{x_1-tx_2>0\}}$。初始法向 $(1,0)$ 乘 $D\Phi_t^{-\mathsf T}$ 得 $(1,-t)$，恰与固定时间对 $x_1-tx_2$ 求微分一致。在断面上，时空法向为 $\lambda(-x_2,1,-t)$、$\lambda\ne0$；它由直接时空微分给出，或用 $\tau=-b\cdot\xi=-\lambda x_2$ 得到。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 流是 $\Phi_t(y)=y+t$，$w=e^{-t^2/2}$，因此
$$
u(t,x)=e^{-t^2/2}\delta(x-t)+e^{-t^2/2}\int_0^t e^{s^2/2}\,ds .
$$
第二项光滑，第一项的系数无零点。时空波前恰为 $(t,t;\lambda(-1,1))$，$\lambda\ne0$，是 $x-t=0$ 的余法向。可用 $\partial_t+\partial_x$ 在这条点质量上恰相消检验等式，剩下的时间系数与零阶项相消；第二项满足普通带源的一阶方程。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 直接时间积分给 $u(t,x)=t\delta_0(x)$。在 $t=0$ 固定时刻，它是零空间分布，空间波前为空；在 $t\ne0$ 时则有空间点质量的全部方向。作为时空分布，$\operatorname{WF}(1\otimes\delta_0)$ 由乘积窗计算，等于 $\{(t,0;0,\xi):\xi\ne0\}$。乘以 $t$ 不会扩大波前，且在 $t\ne0$ 不改变它；波前集是闭集，所以这些点的 $t\to0$ 极限仍在波前内。故时空波前在 $(0,0)$ 仍有 $(0,\xi)$，而空间初值并没有这些奇性。这里是奇异源把奇性输入了方程。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 令 $L$ 为以两法向作行的 $2\times2$ 矩阵，$Lx=(\ell_1(x),\ell_2(x))$。两线不同使 $L$ 可逆，交点处不能有一对相反的平行法向，所以判据成立。选一维逼近核 $\rho_1,\rho_2$，在原坐标中用二维核 $|\det L|\rho_1(\ell_1(x))\rho_2(\ell_2(x))$ 及其缩放；它积分为一。以 $z=Lx$ 作变量变换后，这是 $z$ 坐标中的分离变量平滑，两个分布变成 $\delta(z_1)$、$\delta(z_2)$ 的函数逼近，即 $(\rho_1)_\epsilon(z_1),(\rho_2)_\epsilon(z_2)$。故两者乘积对测试函数 $\phi$ 的配对极限为
$$
\lim_{\epsilon\downarrow0}|\det L|^{-1}\int
  (\rho_1)_\epsilon(z_1)(\rho_2)_\epsilon(z_2)\phi(L^{-1}z)\,dz
=|\det L|^{-1}\phi(0).
$$
所以分布等于 $|\det L|^{-1}\delta_{(0,0)}$，缩放任一法向会改变该系数；若使用单位法向，绝对行列式是两法向夹角的正弦绝对值。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 对任意测试函数，$\langle f\delta_0,\phi\rangle=f(0)\phi(0)$，所以 $f\delta_0=f(0)\delta_0$。非零系数时，在零点的每扇局部窗下变换为同一个非零常数，正负两个方向均为波前；零系数时分布为零，波前为空。$f$ 光滑意味着唯一可进入锥和的 $f$ 频率是 $0$，所以定理的上界仍是 $\operatorname{WF}(\delta_0)$；例如取 $f(x)=x$ 就有严格包含。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 积分表示给出 $\langle (\epsilon-ix)^{-1},\phi\rangle=\int_0^\infty e^{-\epsilon r}\widehat\phi(-r)\,dr$。固定 $\epsilon>0$ 可由绝对可积交换积分；然后用 $\widehat\phi$ 的快降取极限，且所得配对受有限阶半范数控制，故定义了分布 $u$。在远离原点的紧集，光滑函数及其导数收敛到 $i/x$ 的对应项，所以这些位置无波前。在任一原点附近恒一的紧窗 $\chi$ 下，
$$
\widehat{\chi u}(\eta)
=\int_0^\infty\widehat\chi(\eta-r)\,dr
=\int_{-\infty}^{\eta}\widehat\chi(s)\,ds .
$$
当 $\eta\to-\infty$，该尾积分任意阶快降；当 $\eta\to+\infty$，由 Fourier 反演，它趋于 $2\pi\chi(0)=2\pi$，不快降。故 $\operatorname{WF}(u)=\{(0;\xi):\xi>0\}$。自己与自己的坏方向同向，不会出现对向抵消，因此 $u^2$ 满足判据。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 记 $u_\epsilon=(\epsilon-ix)^{-1}$。对一扇紧窗 $\chi$，
$$
\widehat{\chi u_\epsilon}(\eta)
=\int_0^\infty e^{-\epsilon r}\widehat\chi(\eta-r)\,dr .
$$
这族函数在全轴一致由 $\|\widehat\chi\|_{L^1}$ 控制，在负半轴一致由快降尾积分 $\int_{-\infty}^\eta|\widehat\chi(s)|ds$ 控制，而且逐点收敛到 $\widehat{\chi u}$。可取两个坏锥均为非负半轴，引理 10.1 的支配估计对所有 $\epsilon$ 统一成立。故 $(\chi u_\epsilon)^2$ 的测试配对以双 Fourier 积分表示，受控收敛到定理 10.2 对 $\chi u$ 与自身定义的乘积。在 $\chi=1$ 的测试区域，其极限就是 $u^2$。另一方面光滑恒等式 $u_\epsilon'=i u_\epsilon^2$ 和分布求导连续性给 $u_\epsilon^2\to -i u'$。局部覆盖即得全局恒等式。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 命题 5.5 给出 $\operatorname{WF}(\partial_\ell u)\subset\operatorname{WF}(u)$ 和 $v$ 的相应包含，所以右侧仍满足判据。在紧测试支撑附近用相同截断和紧支撑光滑核平滑 $u,v$；对充分小的平滑尺度，截断在测试支撑的邻域是 $1$。在那里求导和平滑交换（截断导数项离开测试区域，被紧核隔开）。对两个平滑函数应用通常的 Leibniz 公式；两项右侧各按定理 10.2 收敛到相应的分布乘积，左侧的导数也按分布求导的连续性收敛。最后对小窗拼合，得结论。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 乘上 $\beta$ 后，测试配对就是 $\int a(x)\beta(x,h(x))\phi(x,h(x))\,dx$。对紧 $K\subset X$，图像 $\{(x,h(x)):x\in K\}$ 是紧集；乘法后支撑是原支撑的闭子集，所以与 $K\times Y$ 的交仍是紧集。用对该图像恒一的纤维窗定义投影，得到 $p_*(\beta u)(x)=a(x)\beta(x,h(x))$。光滑性也直接可见。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 导数的支撑不超出 $\operatorname{supp}u$，仍正合。给定测试函数 $\phi(x)$，选对其紧支撑上方的纤维支撑恒一的 $\theta(y)$。对 $x_\ell$ 求导的配对为 $-\langle u,(\partial_{x_\ell}\phi)\theta\rangle=-\langle p_*u,\partial_{x_\ell}\phi\rangle$，因为 $\partial_{x_\ell}\phi$ 的支撑仍含在原支撑中；对 $y_k$ 求导则为 $-\langle u,\phi\,\partial_{y_k}\theta\rangle=0$，因测试函数恰在 $\operatorname{supp}u$ 附近为零。现在取 $w=\partial_y(\delta(x)\rho(y))=\delta(x)\rho'(y)$；投影为零。而只要 $\rho'(y_0)\ne0$，就是支撑在 $x=0$ 上的非零平面密度，在 $(0,y_0)$ 的波前有 $(\xi,0)$、$\xi\ne0$（第五章例 5.6）。故投影波前的右端非空，包含严格。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 对每个测试函数，$\langle p_*u,\phi\rangle=\int y\rho(y)\phi(y^2)\,dy=0$，因为被积函数是奇函数且积分绝对收敛。对足够小的 $y>0$，源密度 $y\rho(y)=y\ne0$，因此源波前含 $(y^2,y;1,-2y)$。取 $y\downarrow0$ 并用波前的闭性，得到 $(0,0;1,0)$ 也在源波前中。系数在折叠点恰好为零，不会自动让那里变成波前的开空缺。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** $y\mapsto y^3$ 严格单调且每个非零 $x$ 只有一个逆像。分别在两个半轴替换得到
$$
p_*u(x)=\frac{a(\sqrt[3]x)}{3|x|^{2/3}}\qquad (x\ne0).
$$
该式局部可积，原积分在单点 $y=0$ 无质量，故无额外点质量。它在零点两侧均以指数 $-2/3$ 发散，因此在零点不光滑；由于它是实分布，按实截断的共轭对称，正负两个非零方向都属于原点的波前。相比之下，平方折叠在 $x>0$ 有两个逆像、在 $x<0$ 没有逆像，且尖峰指数为 $-1/2$。几何上三次曲线法向 $(1,-3y^2)$ 也只在 $y=0$ 成为水平方向。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 取非负 $\rho\in C_c^\infty(\mathbb R)$ 积分为一，令 $u(x,y)=\rho(y-1/(1-x))$ 对 $x<1$，而对 $x\ge1$ 令其为零。任取有限 $y_*$，当 $x\to1-$ 时纤维中心趋于 $+\infty$，故 $u$ 在 $(1,y_*)$ 的某邻域内恒零，拼接光滑。平移不改积分，故 $x<1$ 时积分为一，否则为零。任选 $\rho(y_0)>0$，则点 $(1-1/j,j+y_0)$ 在支撑中，而第一坐标留在紧区间 $[0,1]$，第二坐标无界。这违背正合性；命题 11.1 的假设不成立，所以光滑函数出现非光滑纤维积分并非反例于该命题。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 写 $d(x)=1+2\alpha x$，在 $[-1,1]$ 上 $d\ge 1-2\alpha_*>0$。分部积分两次，绝对值至多为 $\lambda^{-2}\|T^2 a\|_1$，其中 $Tf=(f/d)'$，商及导数延零，不产生端点项。直接计算
$$
T^2 a=\frac{a''}{d^2}-\frac{3(2\alpha)a'}{d^3}+\frac{3(2\alpha)^2 a}{d^4}.
$$
把分母分别用下界的二、三、四次方控制，分子中的 $|\alpha|$ 用 $\alpha_*$ 控制，给出与 $\alpha$ 无关的 $L^1$ 界。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 在命题 12.2 取 $\sigma=1$。常数项为零，下一项为
$$
\int e^{i\lambda y^2/2}b(y)\,dy
=\frac{i\sqrt{2\pi}\,e^{i\pi/4}\,b''(0)}{2\lambda^{3/2}}
+O(\lambda^{-5/2}).
$$
所给非零条件保证此项不消失。比如仅有 $b'(0)\ne0$ 还不能得到次项：二次相位核是偶函数，会消去振幅的奇部。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 完成平方后取 $y=x+\mu/2$，振幅成为 $b_\mu(y)=a(y-\mu/2)$，并有
$$
I(\lambda)=e^{-i\lambda\mu^2/4}
\int e^{i\lambda y^2} b_\mu(y)\,dy.
$$
写成命题 12.2 的形式（将其中频率取为 $2\lambda$），得到首项 $\sqrt{\pi/\lambda}\,e^{i\pi/4-i\lambda\mu^2/4}a(-\mu/2)$。在精确 Fourier 恒等式中，以 $|e^{-it}-1|\le |t|$ 估计取首项的误差；因 $|\widehat b_\mu|=|\widehat a|$，余项至多为 $\sqrt{\pi/\lambda}(8\pi\lambda)^{-1}\int \xi^2|\widehat a(\xi)|\,d\xi$。这与 $\mu$ 无关，即使驻点落在支撑之外也成立。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** $\phi'(x)=x(x^2-1)$，$\phi''(x)=3x^2-1$。原点的相位为 $0$、二阶导数为 $-1$，贡献 $\sqrt{2\pi/\lambda}e^{-i\pi/4}$。两个非零点的相位均为 $-1/4$、二阶导数均为 $2$，各贡献 $\sqrt{\pi/\lambda}e^{-i\lambda/4+i\pi/4}$。所以
$$
I(\lambda)=\sqrt{\frac{2\pi}{\lambda}}\,e^{-i\pi/4}
+2\sqrt{\frac{\pi}{\lambda}}\,e^{-i\lambda/4+i\pi/4}
+O(\lambda^{-3/2}).
$$

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 直接积分得 $(e^{i\lambda}-1)/(i\lambda)$。取 $\lambda=(2j+1)\pi$，绝对值就是 $2/\lambda$，所以连 $O(\lambda^{-2})$ 都不成立。反例不是相位出现驻点：$\phi'$ 恒为 $1$；而是矩形窗的两处跳跃带来端点贡献。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 替换 $r=u^3/3$ 给 $du=3^{-2/3}r^{-2/3}\,dr$，所以
$$
\operatorname{Ai}(0)=\frac{3^{-2/3}}{\pi}
\int_0^\infty r^{-2/3}\cos r\,dr .
$$
实部计算可用 $e^{-\epsilon r}$ 阻尼。Gamma 积分对实 $w>0$ 给 $\int_0^\infty r^{-2/3}e^{-wr}\,dr=\Gamma(1/3)w^{-1/3}$，两端在 $\operatorname{Re}w>0$ 全纯，故可取 $w=\epsilon-i$，其中幂分支在实正轴取正。去掉阻尼时，在有限区间用局部可积的 $r^{-2/3}$ 支配；在 $r\ge R$ 用分部积分，因为 $r^{-2/3}e^{-\epsilon r}$ 正且单调递减，尾部一致至多 $2R^{-2/3}$。于是
$$
\operatorname{Ai}(0)=\frac{\Gamma(1/3)\cos(\pi/6)}{3^{2/3}\pi}>0.
$$

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** $a(-\sqrt{s})=a(\sqrt{s})$，括号中的指数互为共轭，因此
$$
I(\lambda,s)= 2\sqrt{\frac{\pi}{\lambda\sqrt{s}}}\,a(\sqrt{s})
\cos\left(\frac{2}{3}\lambda s^{3/2}-\frac{\pi}{4}\right)
+O_s(\lambda^{-3/2}).
$$
在正驻点 $\sqrt{s}$，相位值为负而二阶导数为正，所以相位值的项是 $-i(2/3)\lambda s^{3/2}$，Fresnel 因子却是 $e^{+i\pi/4}$，合并后余弦里的偏移是 $-\pi/4$（余弦为偶函数）。负驻点给相反角度。若 $a$ 复值，是这两个指数互为共轭，不要求两个完整贡献互为共轭。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 因 $\partial_u(e^{iu^3/3})=iu^2e^{iu^3/3}$，对称截尾积分为
$$
\frac{e^{iR^3/3}-e^{-iR^3/3}}{i}=2\sin(R^3/3).
$$
可令 $R^3/3=2\pi n+\pi/2$ 或 $2\pi n+3\pi/2$ 取得不同的子列极限，所以连对称极限都不存在。振幅和导数满足增长指数 $d=2$ 的估计，但分部积分的远端项绝对值不再衰减；这正是开边界的原因。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 驻点附近位移 $h$ 的二次项绝对值是 $\lambda\sqrt{s}\,h^2$，所以宽度为 $(\lambda\sqrt{s})^{-1/2}=\lambda^{-1/2}s^{-1/4}$。间距与宽度之比为 $2\lambda^{1/2}s^{3/4}$；同阶意味着 $s\asymp\lambda^{-2/3}$。当比值很小或只有数量级一，不能把两个二次邻域当成彼此隔开的局部对象。这个比较本身不给出任何积分的余项界，仍需定理 13.2 的统一尾估计来证明过渡区公式。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 写 $\delta=\lambda^{-1/3}$，则 $\lambda^{2/3}I$ 是振幅 $\delta^{-1}a(\delta u)$ 的三次振荡积分。由 $a(0)=0$，此振幅的绝对值至多是 $\|a'\|_\infty|u|$，其导数绝对值至多 $\|a'\|_\infty$。因此对有界 $z$，引理 13.1 用 $d=1$ 给 $O(1/R)$ 的一致尾上界；极限振幅 $a'(0)u$ 也如此。在任一固定 $[-R,R]$ 上，$\delta^{-1}a(\delta u)$ 一致收敛到 $a'(0)u$。先取 $R$ 控尾再取 $\delta\downarrow0$，便统一收敛到 $a'(0)\int_\mathbb R u e^{i\psi_z(u)}\,du$。

另一方面，令 $A_R(z)=\int_{-R}^R e^{i\psi_z(u)}du$。它的导数是 $-i$ 乘带振幅 $u$ 的截尾积分。引理 13.1 对 $B=1$ 和 $B=u$ 分别给出 $A_R$ 和 $A_R'$ 的局部一致收敛，由微积分基本定理可对极限求导。因 $\lim_R A_R(z)=2\pi\operatorname{Ai}(-z)$，得到
$$
\int_\mathbb R u e^{i\psi_z(u)}\,du
=i\,\frac{d}{dz}\big(2\pi\operatorname{Ai}(-z)\big)=-2\pi i\,\operatorname{Ai}'(-z).
$$
这证明所给极限；此处的负号来自 $-z$，并非任选符号。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 记 $Db=(1/i)b'$。乘积法则给 $D(bu)=bDu+(Db)u$，再求一次得 $D^2(bu)=bD^2u+2(Db)Du+(D^2b)u$。$d(x)$ 本身放在微分算子的左边，故 $[dD,M_b]u=d(Db)u$，合计
$$
[A,M_b]u=2(Db)Du+\bigl(D^2b+d\,Db\bigr)u.
$$
左符号为 $a(x,\xi)=\xi^2+d(x)\xi$。从 (14.3) 减掉 $ba$ 后，只余一阶项 $(2\xi+d)Db$ 和二阶项 $\tfrac12(2)D^2b$，更高频率导数全为零。按左量子化解释 $\xi$，恰得同样的表达。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 直接有 $\widehat{bu}(\zeta)=\widehat u(\zeta-\eta_0)$。在 $\operatorname{Op}(a)(bu)$ 的积分中令 $\zeta=\xi+\eta_0$，其左符号为 $e^{ix\cdot\eta_0}a(x,\xi+\eta_0)$。减掉 $b\operatorname{Op}(a)$，得到
$$
e^{ix\cdot\eta_0}\int_0^1\eta_0\cdot\partial_\xi a(x,\xi+t\eta_0)\,dt .
$$
沿固定偏移，$\langle\xi+t\eta_0\rangle/\langle\xi\rangle$ 夹在只依赖 $\eta_0$ 的正数之间。每次 $\xi$ 导数仍降一阶；$x$ 导数打到指数只带固定常数。所以该符号满足通常的统一 $m-1$ 阶估计，尽管这个振荡乘子没有定理 14.2 要求的空间无穷远结构。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** $a(\xi)=(1+\xi^2)^{-1}$ 是 $-2$ 阶乘子，$\partial_\xi a=-2\xi/(1+\xi^2)^2$。首个交换项是 $(\partial_\xi a)Db=2i\xi b'(x)/(1+\xi^2)^2$，阶数为 $-3$；(14.4) 的余项属 $\mathcal A^{-4}$。因此整个交换子为至多 $-3$ 阶，由引理 14.1 把 $H^{-1}$ 有界地映到 $H^{(-1)-(-3)}=H^2$。这比仅有一个 $-2$ 阶滤波器的输出多一阶。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 在 (14.2) 中，积分项空间快降，非快降部分只有 $b_\infty a_\infty$。左乘符号 $ba$ 的非快降部分也是它，因而交换子的无穷远乘子部分为零。若两个无穷远值均为一，$AM_b-I$ 即只剩空间快降部分。空间快降并不等于高频平滑：取 $a=1$、$b=1+b_0$ 且 $b_0$ 非零光滑紧支撑。此时 $AM_b-I=M_{b_0}$，符号只是 $b_0(x)$；在任一 $b_0(x)\ne0$ 的点，它不会随 $|\xi|$ 增大而变小，甚至不属于负阶符号类。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** $\xi=0$ 时，(14.2) 是 $(1+\eta^2)^{-1}\widehat b(\eta)$ 的逆变换。根据第八章所用的变换对，它等于
$$
c(x,0)=\frac12\int_{\mathbb R}e^{-|x-y|}b(y)\,dy .
$$
指数核在每个有限距离都严格为正，而非负、非零且连续的 $b$ 在正测集上为正，故 $c(x,0)>0$ 对所有 $x$ 成立。即使输入是局部窗，滤波仍可把平滑的影响送到窗外；这个例子说明为什么选取支持合成的符号类时保留快降而不强行要求紧支撑。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** $p=1+|\xi|^2$，左右两项都是 Fourier 乘子，它们的合成没有位置导数，故
$$
g_0\#p-1=\chi-1+\chi|\xi|^{-2}.
$$
第一项在有界频率上，属任意负阶；第二项在零附近为零，高频按 $|\xi|^{-2}$ 衰减，属于 $-2$ 阶。这里不是一般的 $-1$ 阶粗估计：遗漏的最低项是常数，而且没有系数变化带来的 $-1$ 阶项。由于 $p$ 在所有实频上都正，精确逆的符号可取 $(1+|\xi|^2)^{-1}$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** 高频处 $g_0=1/(b\xi^2)$、$p_m=b\xi^2$。逐项相乘得到 $g_0p-1=a/(b\xi)+c/(b\xi^2)$。第一复合项中，$\partial_\xi g_0=-2/(b\xi^3)$ 乘 $D_x p_m=(Db)\xi^2$，给 $-2Db/(b\xi)$；和低阶符号位置导数的积只有 $-2$ 阶或更低。因此 $-1$ 阶项是 $(a-2Db)/(b\xi)$。取 $d_1=-\chi(\xi)(a-2Db)/(b^2\xi^3)$，并在零附近定义为零。它属于 $\mathcal A^{-3}$，其最高乘积 $d_1p_m$ 正好抵消该项，而合成的附加项至多 $-2$ 阶。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** $s+m=1+2=3$。窗每缩一次，$Q_1$ 将交换子造成的 $m-1$ 阶损失补回 $m$ 阶，净赚一阶；同时 $Q_1$ 作用在已知右端所给的最高阶就是 $3$。因此从 $t=-3$ 依次得到 $-2,-1,0,1,2,3$，共需缩六次。每次都在新的、仍有原点邻域的窗上，不能声称一次截断就消去前一窗未知的全部低阶项。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 取值在 $[0,1]$ 的 $\psi\in C_c^\infty(\mathbb R^2)$，在原点的小邻域恒为一，支撑留在 $|x_1|<1$ 的带内。把两个二阶系数延拓为 $1+\psi x_1^2$ 与 $2+\psi x_1$，一阶系数保持为一；这正是以原点系数为外部常数。主符号为 $(1+\psi x_1^2)\xi_1^2+(2+\psi x_1)\xi_2^2$，两系数都不小于一，因此在全空间不小于 $|\xi|^2$，满足 (15.2)。原方程在 $\psi=1$ 区域不变，应用定理 15.2，在那里从局部 $H^{-1}$ 的右端得到 $u\in H^1_{\mathrm{loc}}$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 在一个跨过 $x_1=0$ 的矩形上取 $u(x)=\mathbf1_{\{x_1>0\}}$。它与 $x_2$ 无关，故作为分布有 $D_2^2u=0$，但它在 $x_1=0$ 跳跃。主符号为 $\xi_2^2$，在所有 $\xi_2=0,\xi_1\ne0$ 的频率方向为零；这些方向正包括跳跃面的法线。构造 $g_0=\chi/p_m$ 时，径向截断只去掉低频，不能去掉这些方向上的高频零点，因此全方向倒数和 (15.2) 的下界在第一步就不存在。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 先对 $x$ 积分，得到 $(2\pi/a)^{1/2}e^{-t^2y^2/(2a)}$，再乘 $e^{-b_0y^2/2}$ 对 $y$ 积分，得 $2\pi/\sqrt{t^2+ab_0}$。原点振幅为一。旋转到正、负二次坐标后，微分算子在原坐标是 $D_J=2\partial_x\partial_y$，所以 $D_J b(0)=0$，$D_J^2 b(0)=4\partial_{xx}\partial_{yy}b(0)=4ab_0$。式 (16.2) 的归一化系数依次为 $1,0,-ab_0/2$；精确式除以 $2\pi/t$ 后是 $(1+ab_0/t^2)^{-1/2}$，其相同系数来自普通二项展开。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** $x^2+4xy+3y^2=(x+2y)^2-y^2$。取 $u=x+2y,v=y$，坐标变换的绝对行列式为一；形状一正一负，故 Fresnel 相位为 $1$。新振幅在原点仍为 $7$，得 $14\pi/t+O(t^{-2})$。直接在原坐标取 Hessian 的绝对行列式也得 $1$，但仅有行列式数值不能代替核对相位。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** $\partial_{x_1}e^{it\phi}=it(1+x_2)e^{it\phi}$。分母不依赖 $x_1$，且在支撑上 $|1+x_2|\ge2/3$，所以逐次分部积分给
$$
I(t)=\frac{(-1)^N}{(it)^N}\int e^{it\phi}(1+x_2)^{-N}\,\partial_{x_1}^Na\,dx,
\qquad |I(t)|\le \left(\frac{3}{2t}\right)^N\|\partial_{x_1}^Na\|_1.
$$
光滑紧支撑让端点项消失；若沿 $x_1$ 使用区间指示函数，第一次分部积分就会读到两端取值。此时不能把普通分片导数等于零理解成积分等于零。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 驻点为 $(-1,0),(1,0)$，相位依次为 $2/3,-2/3$，Hessian 是 $\operatorname{diag}(2x,-1)$，故符号数为 $-2,0$，绝对行列式均为 $2$。因此
$$
I(t)=\frac{2\pi}{t\sqrt2}\left[-i e^{2it/3}+e^{-2it/3}\right]+O(t^{-2}).
$$
首项抵消当且仅当 $e^{4it/3}=-i$，也就是 $4t/3\equiv-\pi/2\pmod{2\pi}$；只取 $t>0$ 的解。这里相消的是首项，不是断言完整积分在那些频率必为零。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 取 $u=x+x^2,v=y$。在选定的小邻域 $x=(-1+\sqrt{1+4u})/2$，故 $dx/du=(1+4u)^{-1/2}$。新振幅在原点附近就是这个 Jacobian；其 $u$ 二阶导数在原点为 $12$，$v$ 二阶导数为零。二次型符号数为零，故
$$
I(t)=\frac{2\pi}{t}\left[1+\frac{6i}{t}+O(t^{-2})\right].
$$
原振幅在驻点附近为常数并不使变换后的振幅为常数；相位的非二次项通过 Jacobian 进入高阶系数，不能简单在原坐标对振幅取 Hessian。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** $C=\{(u,2u)\}$，$F=2x-y$，$|\nabla F|=\sqrt5$，而 $d\mu_C=\sqrt5\,du$。公式给
$$
I(t)=\sqrt{2\pi/t}\,e^{i\pi/4}\int_\mathbb R a(u,2u)\,du+O(t^{-3/2}).
$$
直接令 $u=x,v=2x-y$，则 $(x,y)=(u,2u-v)$ 的绝对 Jacobian 为一。相位是 $v^2/2$；先对 $v$ 用一维二次驻相，首项的振幅恰为 $a(u,2u)$，再对 $u$ 积分。几何做法的 $\sqrt5$ 长度和法向缩放相消，与直接 Jacobian 一致。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 圆上 $|\nabla F|=r/R=1$，振幅为 $R^2$，周长 $2\pi R$。所以首项为 $2\pi R^3(2\pi/t)^{1/2}e^{i\pi/4}$。用极坐标时置 $v=(r^2-R^2)/(2R)$，有 $r\,dr=R\,dv$，得到
$$
I(t)=2\pi R\int e^{itv^2/2}(R^2+2Rv)\chi\!\left(\sqrt{R^2+2Rv}\right)\,dv,
$$
振幅只在环对应的开区间内写这条式并向外延零。它在 $v=0$ 附近是线性的，二阶导数为零。因此 $t^{-3/2}$ 项为零，式 (16.2) 取 $N=2$ 至少给余量 $O(t^{-5/2})$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 临界直线为 $(s,s,s)$。写 $p=(1,0,-1)^\top,q=(0,1,-1)^\top$，$H=pp^\top-qq^\top$。法平面由 $p,q$ 张成；在法平面的一个正交基上，取以这两向量为列的 $2\times2$ 矩阵 $P$，有 $H_N=P\operatorname{diag}(1,-1)P^\top$。其行列式为 $-(\det P)^2=-\det\begin{pmatrix}2&1\\1&2\end{pmatrix}=-3$，故符号数为零。曲线体积 $d\mu_C=\sqrt3\,ds$ 抵消 $\sqrt{|\det H_N|}$，所以
$$
I(t)=\frac{2\pi}{t}\int_\mathbb R a(s,s,s)\,ds+O(t^{-2}).
$$
也可设 $u=x-z,v=y-z,s=z$，逆变换的绝对 Jacobian 为一，$u,v$ 正好是两个相反方向的二次坐标。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 记 $B_j=\int b_j(x)\,dx>0$。两条直线的相位为 $1,-1$，法向二阶导数分别为 $-1,1$。其首项之和为
$$
\left(\frac{2\pi}{t}\right)^{1/2}
\big[B_1e^{i(t-\pi/4)}+B_2e^{-i(t-\pi/4)}\big].
$$
若和为零，两项模必须相同，即 $B_1=B_2$。相等时首项正比于 $\cos(t-\pi/4)$，在且仅在 $t=3\pi/4+m\pi>0$ 时抵消。两条临界线互不相连，不能把它们的常值相位提前合成一份。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** $C=\{y=0\}$，但整个 Hessian 在该直线上为零，核还含法向，违反 (17.1)。先将 $\chi$ 替换为 $1$：新增的振幅 $(1-\chi)e^{-y^4}$ 远离驻点并快速衰减，逐次用 $\partial_y/(4y^3 it)$ 作用在指数上，分部积分后各导数可积、无端点项，故这部分为任意阶衰减。对 $\operatorname{Re}w>0$，
$$
\int_\mathbb R e^{-wy^4}\,dy=\frac{\Gamma(1/4)}{2}w^{-1/4}.
$$
实数 $w>0$ 时由 $u=wy^4$ 得，双方在右半平面全纯，故同式延拓，分支在正实轴取正。取 $w=1-it$，有 $w^{-1/4}=e^{i\pi/8}t^{-1/4}(1+O(t^{-1}))$。乘 $\int b(x)\,dx$ 后首项系数为 $\Gamma(1/4)e^{i\pi/8}\int b/2$，非零。余维仍是一，但真正平衡的法向距离现在是 $t^{-1/4}$ 而不是 $t^{-1/2}$。

</div>


## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** 核关于零为偶函数。因而 $J_\sigma(z)=G_\sigma/2+\int_0^z e^{i\sigma u^2/2}\,du$，加上反号参数正好消掉两个有向积分。将有限截断积分取共轭再令截断远端趋于无穷，得 $J_{-1}(z)=\overline{J_1(z)}$。两参数之差是 $\int_w^z e^{i\sigma u^2/2}\,du$，绝对值至多 $|z-w|$，无需限制在一个有界窗内。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 在 (18.4) 取 $s=0$，Fresnel 首项乘 $a(0)=0$，第二项是 $-a'(0)/(i\sigma\lambda)$。因此 $\lambda I_\sigma(\lambda,0)\to i\sigma a'(0)$。这个极限非零，所以若只留下按 $\lambda^{-1/2}$ 的零首项，则误差确有 $\lambda^{-1}$ 级，不可能被 $O(\lambda^{-3/2})$ 吸收。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 置 $v=x^2/2$，$dv=x\,dx$。原式为
$$
 \int_0^\infty e^{-(1-i\sigma\lambda)v}\,dv
   =(1-i\sigma\lambda)^{-1}
   =i\sigma\lambda^{-1}+O(\lambda^{-2}).
$$
该例的 $a'(0)=1$，所以精确计算给出的相位与端点项的系数一致。这是单独求得的绝对收敛积分，并未将定理扩展到任意非紧支撑振幅。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 记 $W=e^{i\sigma\lambda(x-s)^2/2}$。由 $W'=i\sigma\lambda(x-s)W$，
$$
 I_\sigma(\lambda,s)=
 \frac{a(0)W(0)}{i\sigma\lambda s}
 -\frac1{i\sigma\lambda}\int_0^\infty W(x)\left(\frac{a(x)}{x-s}\right)'dx.
$$
因为 $s<0$ 固定，$x-s\ge |s|$，商的导数光滑紧支撑；对剩下积分再次分部，新的端点项及积分都是 $O_s(\lambda^{-1})$，外面已有一个 $\lambda^{-1}$。因此总余项为 $O_s(\lambda^{-2})$。这里的常数由 $1/|s|$ 的幂控制，靠近端点会变坏；它不能替代同时处理 $s=0$ 的一致估计。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 写 $x=c+y$，得到原来的半轴模型，振幅 $a_c(y)=a(c+y)$、驻点参数 $s-c=z/\sqrt\lambda$。应用 (18.5) 得
$$
 \lambda^{-1/2}a(c)J_\sigma(z)
 +\lambda^{-1}a'(c)\left[zJ_\sigma(z)-\frac{e^{i\sigma z^2/2}}{i\sigma}\right]
 +O_{a,M}(\lambda^{-3/2}),
$$
其中余项还允许依赖 $c$ 所在的固定紧区间。平移不增加振幅导数的上确界，且这一族 $a_c$ 的支撑具有同一个有界包络；定理证明中的同一截断窗和同一批上界因此可对全族采用。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1** 当 $p=-3,q=0$，三次式为 $x(x^2-3)$，根为 $0,\pm\sqrt3$，对应 $\phi''=3x^2-3$ 的值分别是 $-3,6,6$。当 $q=2$，分解为 $(x-1)^2(x+2)$，二重根 $1$ 处为零，单根 $-2$ 处是 $9$。当 $q=3$，局部极大、极小分别为 $5,1$，均为正；故只有左段的一个实根，且为单根。任意双根位置 $w$ 满足 (19.2)，而 $\phi'''(w)=6w$，等于零只能使 $w=0$，于是 $p=q=0$ 是三重根情形。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2** 被积函数恰是 $i^{-1}(e^{iu^4/4})'$，所以截到 $L$ 得
$$
 \int_0^L u^3e^{iu^4/4}\,du=\frac{e^{iL^4/4}-1}{i}.
$$
取 $L=(8\pi n)^{1/4}$ 和 $L=(8\pi n+4\pi)^{1/4}$，分别得到零和 $2i$。故正半轴无反常极限。对称窗上振幅是奇的、相位核是偶的，积分恒零，那是两端同步抵消，不是每端有极限。引理 19.1 断言的是更强的分别收敛。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3** 变换 $u\mapsto-u$ 将相位的线性参数变号，振幅多出 $(-1)^k$；由于两半轴各自收敛，这个替换在全线反常积分合法。于是 $M_1(X,0)=0$。当 $h(0)=0$ 且 $Y=0$，(19.5) 的两项都消掉，只剩在 $X$ 有界时的一致 $O(\lambda^{-3/4})$。若 $h$ 为奇函数且 $q=0$，则原式有偶相位核和奇的紧支撑振幅，积分对任意 $\lambda,p$ 都恒等于零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4** 正半轴置 $v=u^4/4$，因子 $u^2du$ 变成 $4^{-1/4}v^{-1/4}dv$。先乘阻尼 $e^{-\eta v}$，得到 $4^{-1/4}\Gamma(3/4)(\eta-i)^{-3/4}$。分部积分时的端点项按 $R^{-1/4}$ 衰减，导数绝对值为常数乘 $v^{-5/4}$，故去阻尼合法。两半轴相同，得
$$
 M_2(0,0)=\sqrt2\,\Gamma(3/4)e^{3i\pi/8}.
$$
因此 $\partial_X\mathcal P(0,0)=(i/2)\sqrt2\,\Gamma(3/4)e^{3i\pi/8}$，而 $\partial_Y^2\mathcal P(0,0)=-\sqrt2\,\Gamma(3/4)e^{3i\pi/8}$，两者恰相差乘子 $2i$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5** 加上 $\eta$ 只为相位增加 $\eta(w+v)$，减去新常数后为 $w v^3+v^4/4+\eta v$。令三次相位在乘 $\lambda$ 后为一的量级，得 $|v|\asymp(\lambda|w|)^{-1/3}$；在同一宽度上线性项要求 $|\eta|\asymp \lambda^{-2/3}|w|^{1/3}$。四次项的量级是 $\lambda^{-1/3}|w|^{-4/3}$，当 $|w|\asymp\lambda^{-1/4}$ 才达到一。此时 $|p|=3|w|^2\asymp\lambda^{-1/2}$，$|q|=2|w|^3\asymp\lambda^{-3/4}$，连同所算的 $|\eta|\asymp\lambda^{-3/4}$ 一起给出尖点窗口。尺度比较说明该保留哪些项，不代替定理中的尾部误差估计。

</div>

## 第二十章　Weyl 中点核与 Wigner 协变

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1** 乘积 $h_0(q+v/2)h_0(q-v/2)=\pi^{-1/2}e^{-q^2-v^2/4}$，所以
$$
 W(h_0,h_0)(q,\xi)=2e^{-q^2-\xi^2}.
$$
由 $\int e^{-\xi^2}\,\mathrm d\xi=\sqrt{\pi}$，对频率积分并除 $2\pi$ 得 $\pi^{-1/2}e^{-q^2}=|h_0(q)|^2$，单位质量也与 $\|h_0\|_2=1$ 相符。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2** 在 $(q,\xi)=(0,0)$，实奇性给 $f(v/2)\overline{f(-v/2)}=-|f(v/2)|^2$，因此积分为 $-2\|f\|_2^2<0$。但 (20.4) 的两个边缘仍分别为 $|f(q)|^2$ 与 $|(\mathcal F f)(\xi)|^2$，均非负。这是负值与两个正确的物理边缘可以同时成立的例子。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3** 矩阵分别为
$$
 S_b D_s=\begin{pmatrix}s&0\\bs&s^{-1}\end{pmatrix},\qquad
 D_s S_b=\begin{pmatrix}s&0\\b/s&s^{-1}\end{pmatrix}.
$$
相同当且仅当 $b=0$ 或 $s=1$（因 $s>0$）。函数上，两个算子共有 $s^{-1/2}f(x/s)$，其前面的相位分别是 $e^{ibx^2/2}$ 与 $e^{ibx^2/(2s^2)}$；只有同样条件才能对所有 $x$ 一致。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4** 核为 $h(x)\overline{g(y)}$。令 $x=q+v/2,y=q-v/2$，Fourier 反演把 (20.1) 对应的符号写为
$$
 a(q,\xi)=\int e^{-iv\xi}h(q+v/2)\overline{g(q-v/2)}\,\mathrm dv
          =W(h,g)(q,\xi).
$$
直接从核得 $\|T\|_{\mathrm{HS}}=\|h\|_2\|g\|_2$；由 (20.4) 对 $a$ 算得的符号范数为 $\sqrt{2\pi}\|h\|_2\|g\|_2$，正好满足同一归一化。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5** 两份位置整体减去 $b$，相位相减后乘 $e^{i\eta v}$，故 $W(Uf,Ug)(q,\xi)=W(f,g)(q-b,\xi-\eta)$。由 (20.3) 换变量，得到
$$
 U^*\operatorname{Op}^{w}(a)U=\operatorname{Op}^{w}(a(q+b,\xi+\eta)).
$$
它保相空间面积，但除 $b=\eta=0$ 外不固定原点，是仿射平移而非线性映射。

</div>

## 第二十一章　振子 Mehler 核与精确 Egorov

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 取 $t=\pi/2$ 时 $\sin t=1,\cos t=0$，(21.2) 的核为 $e^{-i\pi/4}(2\pi)^{-1/2}e^{-ixy}$，所以 $U(\pi/2)=e^{-i\pi/4}\mathcal F$。Fourier 变换四次等于 $I$，前因子四次为 $e^{-i\pi}=-1$，所以四次复合为 $-I$，八次为 $I$。不是变换的核把波形翻错了，而是波函数留下了相空间不记录的相位。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** 对习题 20.1 的高斯做缩放，或直接积分，得 $W(f_\kappa,f_\kappa)=2e^{-\kappa x^2-\xi^2/\kappa}$。它除以 $2\pi$ 是均值零的二维高斯密度，位置和频率的方差为 $1/(2\kappa)$ 与 $\kappa/2$，交叉矩为零。旋转后位置等于旧坐标 $x\cos t+\xi\sin t$，故由 Wigner 的位置边缘，
$$
 \int x^2|U(t)f_\kappa(x)|^2\,\mathrm dx
    =\frac{\cos^2 t}{2\kappa}+\frac{\kappa\sin^2 t}{2}.
$$
$\kappa=1$ 时原来的相空间高斯是圆对称的，旋转不改变它，二阶矩恒为 $1/2$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 由 (20.2) 或习题 20.5，原图是 $2e^{-(x-b)^2-(\xi-\eta)^2}$。式 (21.5) 令其中心转到
$$
 R_t(b,\eta)=(b\cos t+\eta\sin t,-b\sin t+\eta\cos t).
$$
它的等值线原本是圆，所以形状和幅值都不变。对任意实常数 $\gamma$，将输出乘 $e^{i\gamma}$ 后两份波函数的相位相消，Wigner 图完全一样，因而中心与形状不能给出整体相位。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 由习题 21.1，左边等于 $\mathcal F^{-1}\varphi(X)\mathcal F$，因为两个常相位互相抵消。这恰是乘频率函数的 Fourier 乘子：
$$
 \varphi(D)f=\mathcal F^{-1}\bigl(\varphi(\xi)(\mathcal F f)(\xi)\bigr).
$$
在这里 $\varphi$ 有界，所以两边都是 $L^2$ 上有界算子。推导没有假设与 $\xi$ 无关的 $\varphi(x)$ 在整个相空间快速递减。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** 令 $f_n=\langle f,h_n\rangle$，由 (21.1) 两个时刻输出的差的平方范数为
$$
 \sum_{n\ge0}|e^{-it(n+1/2)}-e^{-i\pi(n+1/2)}|^2|f_n|^2.
$$
每个固定项趋零，全部由 $4|f_n|^2$ 这个可和序列控制，故差趋零。又 $e^{-i\pi(n+1/2)}=e^{-i\pi/2}(-1)^n$；Hermite 函数在反射下恰乘 $(-1)^n$，因此极限为 $e^{-i\pi/2}f(-x)$。整个结论用的是 $L^2$ 强极限，不是把奇异点逐点代入核。

</div>

## 第二十二章

[返回本章](22_husimi_positivity_and_semiclassical_measures.md)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** 两个高斯位置中心分别为 $q_0,q$。配对里组合二次距离后，以 $(q+q_0)/2$ 为新中心，得到位置因子 $e^{-|q-q_0|^2/(4h)}$。在这个中心处的 Fourier 相位频率为 $(p_0-p)/h$，归一化高斯积分的模再给出 $e^{-|p-p_0|^2/(4h)}$。剩余相位模为一。因此
$$
 |\langle\phi_{z_0}^h,\phi_z^h\rangle|^2=e^{-|z-z_0|^2/(2h)} .
$$
乘以 $(2\pi h)^{-d}$ 后正好是 $2d$ 维正态密度，均值 $z_0$，协方差矩阵 $h I_{2d}$。换成 $z=z_0+\sqrt h\,Z$，其中 $Z$ 服从标准高斯，给出对所有有界连续测试的收敛，所以弱极限是 $\delta_{z_0}$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 对任意 $R>0$，当 $|z_h|>R$ 时，上题的高斯表示给出
$$
 \mu_h^{u_h}(\{|z|\le R\})\le
 \mathbb P\!\left(|Z|\ge (|z_h|-R)/\sqrt h\right)\longrightarrow 0 .
$$
若 $a$ 是 Schwartz 函数，可先选大 $R$ 使球外 $|a|$ 任意小，再用球内质量趋零，得到 $\int a\,d\mu_h^{u_h}\to0$。Weyl 测试的差额是 $O(h)$，故也是零。每个测度总质量仍为一，只是不给任何固定紧集留下质量；常数函数 $1$ 不在 $C_0(\mathbb R^{2d})$，局部测试收敛并不隐含总质量收敛。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** 由题 22.1，两原波包配对的模是 $e^{-|z_1-z_2|^2/(4h)}$，故归一化分母的平方趋于 $|\alpha|^2+|\beta|^2>0$。Husimi 展开中的对角两项分别收敛到 $|\alpha|^2\delta_{z_1}$、$|\beta|^2\delta_{z_2}$。对交叉测度，以题 22.1 的模界估计其全变差：
$$
\begin{aligned}
 &2|\alpha\beta|(2\pi h)^{-d}
 \int e^{-(|z-z_1|^2+|z-z_2|^2)/(4h)}\,dz\\
 &\qquad\qquad =2|\alpha\beta|e^{-|z_1-z_2|^2/(8h)} .
\end{aligned}
$$
等号来自以 $(z_1+z_2)/2$ 配方，剩余是归一化高斯。因此归一化后的极限是
$$
 \frac{|\alpha|^2\delta_{z_1}+|\beta|^2\delta_{z_2}}{|\alpha|^2+|\beta|^2}.
$$
对固定分离的包络，极限不读出系数相位；若间距随 $h$ 缩到 $\sqrt h$ 尺度，刚才的交叉项上界就不保证消失。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** 以普通 Fourier 变量 $\kappa$ 写出反 Wick 和 Weyl 的系数差，在一阶后剩下
$$
 \widehat a(\kappa)\left(e^{-h|\kappa|^2/4}-1+h|\kappa|^2/4\right).
$$
$\widehat{\Delta_{q,p}a}=-|\kappa|^2\widehat a(\kappa)$ 给出展开的一阶项。对 $s\ge0$，由二阶积分余项 $e^{-s}-1+s=\int_0^s(s-t)e^{-t}\,dt$ 可知其值在 $0$ 和 $s^2/2$ 之间。平面波 Weyl 算子酉，故余项在算子范数下不超过
$$
 \frac{h^2}{32(2\pi)^{2d}}\int |\kappa|^4|\widehat a(\kappa)|\,d\kappa .
$$
积分有限，所求展开成立。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** 动量边缘等于密度 $|\mathcal F_hu|^2$ 与 $\rho_h$ 的卷积，两者质量为一。因此可把它表示成独立的 Fourier 动量随机变量 $P$ 与中心在零、高斯协方差为 $(h/2)I_d$ 的随机变量之和。均值保留 $\int p|\mathcal F_hu(p)|^2\,dp=\langle P_hu,u\rangle$，第一个等号的积分由有限二阶矩保证。投影到任一单位向量 $e$ 后，两部分仍独立、方差相加，故多出 $h/2$。若 $|x|u\in L^2$，换用位置边缘 $\rho_h*|u|^2$，位置均值为 $\int x|u(x)|^2\,dx$，每个单位方向的额外方差同为 $h/2$。

</div>

## 第二十三章

[返回本章](23_oscillator_quasimodes_and_invariant_wigner_measures.md)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 用 $m=(x+y)/2,r=x-y$ 表示中点及相对坐标。在核上，左右乘位置势后取平均，因子为 $(|x|^2+|y|^2)/4=|m|^2/2+|r|^2/8$。因为 $\Delta_p e^{ir\cdot p/h}=-|r|^2 e^{ir\cdot p/h}/h^2$，将 $\Delta_p$ 从相位通过两次分部积分转给测试符号，得到
$$
 \tfrac12\left(\tfrac{|x|^2}{2}A_h+A_h\tfrac{|x|^2}{2}\right)
 =\operatorname{Op}_h^w\left(\tfrac{|q|^2}{2}a-\tfrac{h^2}{8}\Delta_p a\right).
$$
只乘第 $j$ 个坐标平方的一半时，因子换成 $m_j^2/2+r_j^2/8$，所以符号为 $(q_j^2/2)a-(h^2/8)\partial_{p_j}^2a$。位置修正只需要在动量积分中移导数，没有从中点坐标取得任何新导数。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** $P=hs$，而密度 $g_n$ 的 $s$ 均值、方差都是 $n+1$，所以 $\mathbb E P=h(n+1)$、$\operatorname{Var}(P)=h^2(n+1)$。相对于本征值 $\lambda_h=h(n+\tfrac12)$，均值恰多 $h/2$。若 $\varepsilon>h/2$，事件 $|P-\lambda_h|>\varepsilon$ 蕴含 $|P-\mathbb EP|>\varepsilon-h/2$，因此
$$
 \mathbb P(|P-\lambda_h|>\varepsilon)
 \le \frac{h^2(n+1)}{(\varepsilon-h/2)^2}.
$$
固定 $\varepsilon$ 时，分子是 $h(h(n+\tfrac12)+h/2)=O(h)$，所以上界趋零。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 记 $r=\sqrt{2E}$。角均匀时，位置是 $r\cos\theta$；每个 $-r<x<r$ 有两支原像，每支的绝对导数为 $\sqrt{r^2-x^2}$，所以边缘密度为
$$
 \frac{1_{(-r,r)}(x)}{\pi\sqrt{r^2-x^2}} .
$$
端点没有原子：各自只有一个角原像。证明实际位置分布的收敛时，对任意 $f\in C_c(\mathbb R)$，Husimi 测试 $f(q)$ 虽不是相空间的紧支函数，但可用相空间大球截断；误差由统一二阶矩尾界控制。因而 $\int f(q)\,d\mu_h^{u_h}\to\int f(q)\,d\mu$。而此积分又是 $\int(f*\rho_h)(x)|u_h(x)|^2dx$，与直接测试 $f$ 的差至多 $\|f*\rho_h-f\|_\infty\to0$。最后实际位置分布也因统一二阶矩有紧性，所以在 $C_c$ 上的收敛提升到对所有有界连续函数的弱收敛。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 共同相位乘在全部 Husimi 系数上，取模平方后严格抵消。相对相位只作用在 $n+1$ 项；利用 $\langle u_{n,h},\phi_z^h\rangle$ 的角依赖 $e^{-in\theta}$，交叉项乘子从 $\cos\theta$ 变为 $\cos(\theta-\varphi)$。径向估计不变，极限角密度为 $(1+\cos(\theta-\varphi))/(2\pi)$。将第一矩定义为 $\int e^{i\theta}\,d\mu_\theta$，则
$$
 \int_0^{2\pi}e^{i\theta}\frac{1+\cos(\theta-\varphi)}{2\pi}\,d\theta
 =\frac{e^{i\varphi}}{2}.
$$
即使两项能量差趋零，改变其相对相位仍可在同一个能量圆上改变测度。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 对 $n\to\infty$ 取 $h^{(n)}=E/(n+1)$。第一列取 $u_{n,h^{(n)}}(x_1)u_{0,h^{(n)}}(x_2)$，第二列交换两个坐标。两列都是本征值 $h^{(n)}(n+1)=E$ 的单位本征态。探针为两个一维探针的张量积，故两列的 Husimi 测度分别为对应的一维 Husimi 因子的乘积。激发坐标的测度由本章径向公式趋于能量为 $E$ 的圆上的均匀测度；基态坐标由上一章的单包公式趋于原点的 Dirac 测度。乘积测度的收敛可先对分离的连续紧支测试验证，再用紧性和这些测试在紧集上的均匀逼近推广。两列极限分别支撑在只激发第一及只激发第二坐标的不同圆上。尽管两者都在同一个总能量壳并对 $R_t$ 不变，极限并不相同。

</div>

## 第二十四章

[返回本章](24_weyl_moyal_products_and_fourier_moment_commutators.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 在约定的斜对称式下，
$$
 \sigma(k,l)=1\cdot(-1)-2\cdot3=-7,\qquad k+l=(1,4).
$$
因此
$$
 V_h(k)V_h(l)=e^{-7ih/2}V_h(1,4),\qquad
 V_h(l)V_h(k)=e^{7ih/2}V_h(1,4).
$$
二者相减得 $-2i\sin(7h/2)V_h(1,4)$。由群律以及酉性，第一个乘积的逆为 $e^{7ih/2}V_h(-1,-4)$，第二个的逆为 $e^{-7ih/2}V_h(-1,-4)$；依次应用公式 $V_h(k)^*=V_h(-k)$ 也得到同样的结果。例如第一个的逆是 $V_h(-l)V_h(-k)$，斜对称式取值为 $\sigma(-l,-k)=7$，正好给出所列相位。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 由有限一阶矩和主导收敛，
$$
 \nabla_z a(z)=\int ik e^{ik\cdot z}\,d\nu(k),
$$
所以向量积分三角不等式给 $|\nabla_z a(z)|\le\int|k|\,d|\nu|(k)=M_1(a)$。指定余弦的频率测度是 $(\delta_{(3,4)}+\delta_{(-3,-4)})/2$，两个频率长度都是五，故
$$
 M_0=1,\qquad M_1=5,\qquad M_3=125 .
$$
而实际梯度为 $-(3,4)\sin(3x+4\xi)$，其欧氏大小的上确界恰为五。这核对了矩定义中的绝对变差及归一化，也表明一阶梯度界可达到等号。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 令 $\varepsilon,\delta\in\{-1,1\}$，余弦的每份测度由两个权为 $1/2$ 的点质量表示，对应 $k=(\varepsilon,0),l=(0,\delta)$。于是 $\sigma(k,l)=-\varepsilon\delta$；括号的对应系数为 $\varepsilon\delta$，缩放交换子的系数为 $(2/h)\varepsilon\delta\sin(h/2)$。逐项求和即
$$
 \frac ih[A_h(\cos x),A_h(\cos\xi)]
 =\frac{2\sin(h/2)}h A_h(-\sin x\sin\xi).
$$
因为 $\{\cos x,\cos\xi\}=-\sin x\sin\xi$，括号符号的 Fourier 零阶矩至多为一；由 $|\sin t-t|\le|t|^3/6$，右端相对 $A_h(-\sin x\sin\xi)$ 的误差范数不超过 $h^2/24$，也正是三阶矩界（两个三阶矩均为一）所给的结果。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 相空间维数为二，按本章 Fourier 变换约定，
$$
 \widehat a(k)=2\pi e^{-|k|^2/2},\qquad
 d\nu(k)=(2\pi)^{-1}e^{-|k|^2/2}\,dk .
$$
换成极坐标并做 $s=r^2/2$ 的换元，
$$
 M_m=\int_0^\infty r^{m+1}e^{-r^2/2}\,dr
 =2^{m/2}\Gamma(1+m/2).
$$
于是 $M_0=1,M_1=\sqrt{\pi/2},M_2=2,M_3=3\sqrt{\pi/2}$。对于具有相同矩的第二符号，乘积二阶界的系数为 $M_2(a)M_2(b)/8=4/8=1/2$，故误差至多 $h^2/2$。缩放交换子差的系数为
$$
 \frac{M_3(a)M_3(b)}{24}=\frac{9\pi/2}{24}=\frac{3\pi}{16},
$$
故该差至多 $(3\pi/16)h^2$。这里没有声称该第二符号必产生等号；若它就是 $a$，交换子反而为零。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 第一种括号 $(V_h(k)V_h(l))V_h(m)$ 的相位指数是
$$
 \frac{ih}{2}\bigl(\sigma(k,l)+\sigma(k+l,m)\bigr)
 =\frac{ih}{2}\bigl(\sigma(k,l)+\sigma(k,m)+\sigma(l,m)\bigr).
$$
第二种括号 $V_h(k)(V_h(l)V_h(m))$ 的相位指数为 $ih(\sigma(l,m)+\sigma(k,l+m))/2$，由双线性恰相同。末端算子均为 $V_h(k+l+m)$。若交换最前两频率，只有 $\sigma(k,l)$ 变成 $-\sigma(k,l)$，其他两项交换位置但和不变，故新乘积比原乘积多一因子 $e^{-ih\sigma(k,l)}$。因末端算子酉，完全不变当且仅当 $h\sigma(k,l)\in2\pi\mathbb Z$，其中包含 $\sigma(k,l)=0$ 的情况。

</div>

## 第二十五章

[返回本章](25_bounded_egorov_and_invariant_semiclassical_measures.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 初值在 $[-1,1]^2$，当 $|t|\le1$ 时，曲线 $(x+t,\xi)$ 位于 $[-2,2]\times[-1,1]$，始终在 $\chi$ 恒为一的矩形内部。此处 $p=\xi$，故 $X_p=(1,0)$；所列曲线满足 Hamilton 方程，由唯一性，
$$
 \Phi_t(x,\xi)=(x+t,\xi),\qquad a_t(x,\xi)=(x+t)^2 .
$$
在这些初值附近的同样内部区域，关于 $x$ 微分为 $2(x+t)$。于是
$$
 \{p,a_t\}=\partial_\xi p\,\partial_x a_t
            -\partial_x p\,\partial_\xi a_t
          =2(x+t)=\frac{d}{dt}a_t .
$$
符号方向为沿流向前复合，不是 $(x-t)^2$；后者对应相反时间。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 定理的误差界代入三阶矩的已知估计，成为
$$
 \begin{aligned}
 &\|U_h(t)^*A_h(a)U_h(t)-A_h(a_t)\|\\
 &\le\frac{3h^2}{24}\int_0^{|t|}5e^{2s}\,ds
 =\frac5{16}h^2(e^{2|t|}-1).
 \end{aligned}
$$
因此对 $|t|\le T$ 的统一界为 $5h^2(e^{2T}-1)/16$。固定 $T$ 时是二阶误差。如果让 $T$ 无界增长，不能直接把括号里的因素视为固定常数，必须重新考察增长速度。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** $p$ 在自己支撑之外为零，所以 $a$ 在那里也为零；它是光滑紧支撑符号。链式法则给
$$
 \{p,a\}=\rho'(p)\{p,p\}=0 .
$$
故 $p$ 和 $a$ 都沿 $X_p$ 的流保持不变，$a_t=a$。定理 24.4 应用于两个符号而括号为零，给
$$
 \|[P_h,A_h(a)]\|
 \le\frac{h^3}{24}M_3(p)M_3(a).
$$
这只控制非交换项的小量，不推出它为零。一般而言，将经典复合函数 $\rho(p)$ 作 Weyl 量子化，并不由定义等同于把同一个函数通过算子泛函演算作用在 $P_h$ 上；后者才必与 $P_h$ 精确交换。经典恒等式本身不能代替该算子恒等式的证明。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 由定理 25.4 中的比较公式，
$$
 \|U_h(t)u_h-e^{-itE_h/h}u_h\|_2\le |t|h^{1/2}.
$$
两个向量均归一化，因此其经过 $A_h(a)$ 的二次型之差至多 $2\|A_h(a)\|$ 乘以上述距离；而总体相位抵消。再利用 Egorov 误差，
$$
 \begin{aligned}
 &|\langle A_h(a_t)u_h,u_h\rangle-\langle A_h(a)u_h,u_h\rangle|\\
 &\le2M_0(a)|t|h^{1/2}
 +\frac{h^2M_3(p)}{24}\int_0^{|t|}
 M_3(a_{\operatorname{sgn}(t)s})\,ds .
 \end{aligned}
$$
对每个固定 $t$ 两项均趋零，因此任意半经典测度对该流不变。要进一步说它位于某个特定能量壳，需要另有 $E_h$ 收敛的假设；题设的不变性界并不依赖于这个额外假设。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 将 $d=2,N=3$ 代入命题 25.5 的限制核估计，得到
$$
 C h^{-2}(1+2(h^{-1}-R-1)/h)^{-3}
 =O(h^{2\cdot3-2})=O(h^4).
$$
这当然是 $o(h)$，所以取测试符号为 $p$ 即得到足够小的准模残差。对任意紧空间支撑的测试符号，同样的估计给二次型趋零，故极限测度为零。归一化状态序列在每个 $h$ 上都具有质量一；但是紧支撑测试函数不能看到越来越远的平移位置，而弱极限的定义并没有要求序列的质量在一个共同紧集内。零能量壳包括 $p$ 支撑之外的无穷远区域，因而状态与极限测度的质量差并不矛盾。

</div>

## 第二十六章

[回到本章习题](26_free_schrodinger_wigner_shear_and_packet_spreading.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

协方差矩阵为
$$
       \frac h2\begin{pmatrix}1+(t/m)^2&t/m\\t/m&1\end{pmatrix},
$$
其行列式为 $h^2/4$。已知 $P_t=p$ 时，$tP_t/m$ 只是一个确定的平移，原位移 $X_0$ 又与 $P_t=P_0$ 独立，因此 $X_t$ 的条件方差仍为 $h/2$。增长的无条件方差正来自未知动量产生的平移差。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

位置方差只依赖 $t^2$，动量方差与时间无关，所以二者在 $\pm t$ 时相同。互协方差为 $ht/(2m)$，反向时变号。一旦 $t\ne0$，居中的相空间图的倾斜方向不同，但两个边缘的宽度不能给出这个符号。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$\bar x_{t_h}=x_0+\tau p_0/(m\sqrt h)$ 因 $p_0\ne0$ 离开任何固定有界区间，而位置方差为 $h/2+\tau^2/(2m^2)$，有统一上界。若区间包含于 $[-R,R]$，落在区间要求 $|X_{t_h}-\bar x_{t_h}|\ge |\bar x_{t_h}|-R$，切比雪夫不等式给概率趋零。减去平均位置后，推论 26.2 给方差 $\tau^2/(2m^2)$ 的概率高斯，并非零测度；差别在于测试区间是否跟着质心移动。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

用独立的 $Z_1,Z_2\sim N(0,1/2)$ 表示居中位置 $\sigma_h Z_1+(t_h h/(m\sigma_h))Z_2$。第一项趋零，第二项在 $t_h\asymp\sigma_h/h=h^{\alpha-1}$ 开始不容忽略。更精确地，取 $t_h h/\sigma_h\to\tau\in(0,\infty)$，则移动位置弱收敛到 $N(0,\tau^2/(2m^2))$。动量扰动 $hZ_2/\sigma_h$ 仍趋零，因为 $\alpha<1$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

Lipschitz 不等式配合 Cauchy–Schwarz 给
$$
 \big|\mathbb E\,a(X_t,P_t)-a(\bar x_t,p_0)\big|
      \le L\!\left(\sqrt{\operatorname{Var}(X_t)}
                  +\sqrt{\operatorname{Var}(P_t)}\right)
      = L\sqrt{h/2}\left(\sqrt{1+(t/m)^2}+1\right).
$$
当 $\sqrt h\,t_h\to0$ 时右边趋零。即便 $\bar x_{t_h}$ 正在离开固定空间窗口，这个与当地质心相比的估计仍成立。

</div>

## 第二十七章

[回到本章习题](27_quadratic_dilation_and_logarithmic_packet_scale.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

两次应用 (27.1) 使振幅因子相乘、位置缩放相乘，得到 $e^{-\gamma(t+s)/2}u(e^{-\gamma(t+s)}x)$。在范数平方中用 $y=e^{-\gamma t}x$ 得 $dx=e^{\gamma t}dy$，恰抵消平方振幅 $e^{-\gamma t}$。在零处的导数为 $-\gamma u/2-\gamma x u'$，所以 $ih$ 乘该导数得到 $-ih\gamma(x\partial_x+1/2)u$。省去 $1/2$ 就省去了抵消体积伸长所需的振幅。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$A_h=h^{1/2-\gamma c}$、$B_h=h^{1/2+\gamma c}$。当 $c<(2\gamma)^{-1}$ 时两者都趋零，极限是原点点质量。当 $c=(2\gamma)^{-1}$ 时 $A_h=1,B_h=h$，用 (27.3) 的 $s=0$ 得 $|\psi(x)|^2\,dx\otimes\delta_0(dp)$。当 $c>(2\gamma)^{-1}$，$A_h$ 趋无穷，紧支撑测试趋零，范数并未因此损失。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$\operatorname{Var}(X_t)=e^{4s}/2$、$\operatorname{Var}(P_t)=h^2 e^{-4s}/2$，乘积为 $h^2/4$。在同一个 $h$ 的临界时刻附近多走 $s$，只按相反的倍率改变两方向方差，保持乘积。沿临界时间族把 $h$ 变小，位置方差不变、动量方差按 $h^2$ 下降，乘积也随之变小。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

(27.2) 把中心送到
$$
      (e^{\gamma s}x_0/\sqrt h,\ \sqrt h\,e^{-\gamma s}p_0).
$$
位置中心离开任何固定有界区间，方差却仍为 $e^{2\gamma s}/2$；用切比雪夫不等式，位置在固定区间内的质量趋零，故相空间紧支撑读数也趋零（此时高斯 Wigner 为正）。减去位置中心后，位置保持该方差的中心高斯，动量中心和方差都趋零，得到非零概率极限 $N(0,e^{2\gamma s}/2)\otimes\delta_0$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

$|\psi(X)|^2=2X^2 e^{-X^2}/\sqrt\pi$；归一化来自 $\int X^2 e^{-X^2}\,dX=\sqrt\pi/2$。按 (27.3)，临界位置密度为
$$
        \frac{2e^{-3\gamma s}}{\sqrt\pi}x^2
                              e^{-e^{-2\gamma s}x^2}.
$$
它在中心恰为零而在中心两侧有峰；中心高斯则在零处最大。这是初始位置形状在临界时标仍可见的一个例子。

</div>
