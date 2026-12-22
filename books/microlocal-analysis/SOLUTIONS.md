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
