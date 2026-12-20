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
