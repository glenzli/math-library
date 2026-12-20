# 第一章　局部化如何区分 Fourier 方向

一张平面图像被直线 $x_1=0$ 分成两半：左边的灰度是零，右边是一。沿着分界线走，灰度没有变化；横穿分界线，灰度立刻跳了一次。能不能只看这条线上某一点附近的 Fourier 变换，就分辨出哪种方向遇到了跳跃？

整张图像无限大，不能直接用通常的 Fourier 积分。剪下一块矩形倒是能积分，但矩形的边缘也会出现跳跃，算出来的高频成分就不一定来自原来的分界线。我们换一扇边缘逐渐淡出的窗：中心保留原样，远处平滑地归零。然后让频率越来越高，比较两种振荡：一种沿分界线变化，另一种垂直于分界线变化。频率向量的长度可以一样大，它们在积分中相消的速度却不一样。

## 1.1 用光滑窗观察局部

《Fourier 分析与调和分析》第一章从周期函数提取离散频率；这里考察实空间里的紧支撑函数，频率取连续值。
**定义 1.1（局部截断与 Fourier 变换）。** 设 $n\ge1$，$\Omega\subset\mathbb R^n$ 为开集，$p\in\Omega$。记 $C_c^\infty(\Omega)$ 为支撑是 $\Omega$ 的紧子集的光滑函数空间。若实值函数 $\chi\in C_c^\infty(\Omega)$ 在 $p$ 的某个开邻域内恒等于 $1$，就称它为 $p$ 处的截断。不要求 $\chi$ 非负。对局部可积函数 $u$，用 $\chi$ 局部化就是取 $\chi u$，并在 $\Omega$ 外补零。对 $f\in L^1(\mathbb R^n)$，采用约定
$$
\widehat f(\xi)=\int_{\mathbb R^n}f(x)e^{-ix\cdot\xi}\,dx,
\qquad \xi\in\mathbb R^n.
$$

截断的支撑可以放在 $p$ 的任意开邻域 $V\subset\Omega$ 内。取闭球 $\overline{B(p,2r)}\subset V$。令 $E(s)$ 在 $s>0$ 时等于 $e^{-1/s}$，在 $s\le0$ 时等于零。正半轴上，逐阶求导得到的都是 $e^{-1/s}$ 乘以 $1/s$ 的多项式。这些表达式除以 $s$ 后仍在 $s\downarrow0$ 时趋于零，因此逐阶取差商可知，$E$ 在零点光滑且各阶导数都为零。于是
$$
\rho(s)=\frac{E(s)}{E(s)+E(1-s)}
$$
光滑，分母处处为正。它在 $s\le0$ 时等于零，在 $s\ge1$ 时等于一。取 $\chi(x)=\rho((4r^2-|x-p|^2)/(3r^2))$，便得到所需的窗，而且 $0\le\chi\le1$。

**命题 1.2（光滑紧支撑函数的快降）。** 设 $n\ge1$，$f\in C_c^\infty(\mathbb R^n)$。对每个非负整数 $N$，存在常数 $C_N$，使得对所有 $\xi\in\mathbb R^n$，
$$
|\widehat f(\xi)|\le C_N(1+|\xi|)^{-N}.
$$

**证明。** 当 $|\xi|\ge1$ 时，至少有一个坐标满足 $|\xi_j|\ge|\xi|/\sqrt n$。按定义 1.1 的变换约定，在 $x_j$ 上分部积分 $N$ 次。紧支撑使两端的边界项都为零，得到
$$
(i\xi_j)^N\widehat f(\xi)=\widehat{\partial_j^N f}(\xi).
$$
右端的绝对值不超过 $\|\partial_j^N f\|_{L^1}$，于是
$$
|\widehat f(\xi)|\le n^{N/2}|\xi|^{-N}
\max_{1\le j\le n}\|\partial_j^N f\|_{L^1}.
$$
这里取了所有坐标的最大值，所以虽然 $j$ 随 $\xi$ 改变，估计常数却不用跟着变。当 $|\xi|<1$ 时，直接用 $|\widehat f(\xi)|\le\|f\|_{L^1}$。在前一种情形有 $1+|\xi|\le2|\xi|$，在后一种情形有 $1+|\xi|\le2$，故两条估计可以合成所求的一条。

**反例 1.3（硬裁剪会添出高频）。** 将常函数 $1$ 硬裁成 $f=\mathbf 1_{[0,1]}$，虽得到紧支撑函数，却没有命题 1.2 的快降。

**验证。** 对 $\tau\ne0$，直接积分得
$$
\widehat f(\tau)=\int_0^1 e^{-it\tau}\,dt=\frac{1-e^{-i\tau}}{i\tau}.
$$
在 $\tau=0$ 时，变换值为 $1$。取 $\tau=(2m+1)\pi$，其中 $m=0,1,2,\ldots$，便有 $|\widehat f(\tau)|=2/|\tau|$，所以连 $N=2$ 的估计也不成立。原函数无处跳跃；这里的慢衰减来自裁剪的两个端点。

## 1.2 半轴积分留下端点项

光滑的窗不制造台阶，但也不会抹掉窗中央本来就有的台阶。先看一维：乘上台阶以后，即使用的是同一扇光滑窗，积分也从整条实轴变成了半轴。零点就成了一个不能丢掉的端点。

**定义 1.4（Heaviside 函数）。** 在 $\mathbb R$ 上，令 $H(t)=1$ 当 $t>0$，令 $H(t)=0$ 当 $t\le0$。零点的取值不影响积分，也不影响它作为局部可积函数所定义的分布。

**命题 1.5（半轴积分的边界项）。** 对任意 $a\in C_c^\infty(\mathbb R)$ 和 $\tau\in\mathbb R\setminus\{0\}$，有
$$
\left|\widehat{aH}(\tau)-\frac{a(0)}{i\tau}\right|
\le \frac{|a'(0)|+\int_0^\infty |a''(t)|\,dt}{|\tau|^2}.
$$
若 $a(0)\ne0$，则存在 $T>0$，使得当 $|\tau|\ge T$ 时，
$$
|\widehat{aH}(\tau)|\ge \frac{|a(0)|}{2|\tau|}.
$$

**证明。** 按定义 1.4，只需在 $[0,\infty)$ 上积分。第一次分部积分时，上端因紧支撑而没有贡献，下端给出 $a(0)/(i\tau)$。对余下的积分再做一次，得到
$$
\widehat{aH}(\tau)
=\frac{a(0)}{i\tau}+\frac{a'(0)}{(i\tau)^2}
 +\frac{1}{(i\tau)^2}\int_0^\infty a''(t)e^{-it\tau}\,dt.
$$
对后两项取绝对值得到第一条估计。若 $a(0)\ne0$，取 $T$ 足够大，使误差上界不超过 $|a(0)|/(2|\tau|)$，再用反三角不等式即得下界。正负两侧的 $\tau$ 都适用。

若 $a(0)=0$，首项消失，但这只能从上式得到二次衰减的上界，不能推出任意次衰减。定义 1.1 要求观察跳点时窗在零点附近恒等于 $1$，所以不会把跳跃的首项一同乘掉。

**例题 1.6（同一扇窗，两条频率轴）。** 令 $u(x_1,x_2)=H(x_1)$。取零点处的一维截断 $a,b$，且 $b\ge0$；令 $\chi(x_1,x_2)=a(x_1)b(x_2)$。比较 $\widehat{\chi u}(\tau,0)$ 与 $\widehat{\chi u}(0,\tau)$ 在 $|\tau|\to\infty$ 时的衰减。

**解。** 被积函数绝对可积，故由 Fubini 定理，
$$
\widehat{\chi u}(\xi_1,\xi_2)=\widehat{aH}(\xi_1)\widehat b(\xi_2).
$$
在法向轴上，$\widehat b(0)=\int b>0$，因为 $b$ 非负且在零点附近等于 $1$。由命题 1.5 及 $a(0)=1$，$|\widehat{\chi u}(\tau,0)|$ 对充分大的 $|\tau|$ 有正的 $1/|\tau|$ 量级下界，也有同阶上界。在切向轴上，$\widehat{aH}(0)$ 是一个有限常数，命题 1.2 给出：对每个非负整数 $N$，存在 $C_N$，使 $|\widehat{\chi u}(0,\tau)|\le C_N(1+|\tau|)^{-N}$ 对所有 $\tau$ 成立。两条轴上的变换都趋于零，区别在于能否任意提高衰减的幂次。

## 1.3 不只看一条射线

例题 1.6 比较的是两条轴。但如果频率稍稍偏离其中一条轴，原来的估计还能不能用？要认定某个方向没有检测到奇异性，需要让估计管住方向附近的一整束频率，而不能只在一条射线上成立。

**定义 1.7（开锥与锥内快降）。** 设 $n\ge1$。非空开集 $\Gamma\subset\mathbb R^n\setminus\{0\}$ 若满足 $\xi\in\Gamma$、$r>0$ 时总有 $r\xi\in\Gamma$，就称为开锥。函数 $F:\Gamma\to\mathbb C$ 在 $\Gamma$ 内快降，是指对每个非负整数 $N$，存在一个常数 $C_N$，使得
$$
|F(\xi)|\le C_N(1+|\xi|)^{-N}
\qquad\text{对所有 }\xi\in\Gamma.
$$

同一个 $C_N$ 要管住整个锥，而不是为锥内每条射线另选一个常数。开锥只要求对正倍数封闭，并不把 $\xi$ 和 $-\xi$ 视为同一个方向。零频率没有方向，不参与判定。

为使定义也能用于点质量，下面允许 $u$ 是分布，记为 $u\in\mathcal D'(\Omega)$。它把每个复值测试函数 $\varphi\in C_c^\infty(\Omega)$ 线性地送到一个数 $\langle u,\varphi\rangle$，不对 $\varphi$ 取共轭。还要求：对每个紧集 $K\subset\Omega$，有常数 $C_K\ge0$ 和非负整数 $m_K$，使每个支撑含于 $K$ 的 $\varphi$ 满足
$$
|\langle u,\varphi\rangle|
\le C_K\max_{|\alpha|\le m_K}\|\partial^\alpha\varphi\|_\infty,
$$
其中 $\alpha$ 记各坐标上的求导次数，$|\alpha|$ 是总次数。对局部可积函数，配对 $\langle u,\varphi\rangle=\int_\Omega u(x)\varphi(x)\,dx$ 满足这个条件，取 $m_K=0$ 和 $C_K=\int_K|u(x)|\,dx$ 即可。

**定义 1.8（波前集）。** 设 $\Omega\subset\mathbb R^n$ 是开集，$u\in\mathcal D'(\Omega)$，$p\in\Omega$，$\xi^0\in\mathbb R^n\setminus\{0\}$。对 $p$ 处的截断 $\chi$，定义局部化后的变换为
$$
\widehat{\chi u}(\xi)=\langle u,\chi(x)e^{-ix\cdot\xi}\rangle.
$$
配对中的函数是紧支撑测试函数；当 $u$ 局部可积时，这与定义 1.1 的积分一致。若存在一个 $p$ 处的截断 $\chi$ 和一个包含 $\xi^0$ 的开锥 $\Gamma$，使 $\widehat{\chi u}$ 在 $\Gamma$ 内快降，就规定 $(p,\xi^0)\notin\operatorname{WF}(u)$。不存在这样的选择时，规定 $(p,\xi^0)\in\operatorname{WF}(u)$。由后一类点与方向组成的集合 $\operatorname{WF}(u)$ 称为 $u$ 的波前集。

排除一个点与方向，只需找到一扇合适的窗和一个合适的锥。反过来，一扇窗的失败并不能说明这个方向在波前集里：也许换一扇就成功了。要证明属于波前集，必须排除所有这样的选择。

**例题 1.9（一维跳点的两个方向）。** 视 $H$ 为 $\mathbb R$ 上的分布，求 $\operatorname{WF}(H)$。

**解。** 若 $p\ne0$，取支撑完全落在 $p$ 所在半轴的截断。此时 $\chi H$ 等于零或 $\chi$，命题 1.2 给出所有方向的快降。若 $p=0$，任意截断 $a$ 都满足 $a(0)=1$。命题 1.5 的下界在正负两侧都成立，而包含任一非零频率的开锥都包含它的所有正倍数。因此在任一个方向上，$N=2$ 的估计都不可能成立。按定义 1.8，
$$
\operatorname{WF}(H)=\{(0,\tau):\tau\in\mathbb R\setminus\{0\}\}.
$$

## 1.4 平面上一条直边

**命题 1.10（直线台阶的波前集）。** 设 $u$ 是 $\mathbb R^2$ 上由 $u(x_1,x_2)=H(x_1)$ 给出的分布，则
$$
\operatorname{WF}(u)
=\{((0,y),(\tau,0)):y\in\mathbb R,\ \tau\in\mathbb R\setminus\{0\}\}.
$$

**证明。** 若 $p$ 不在直线 $x_1=0$ 上，取支撑在 $p$ 所在开半平面内的截断，$\chi u$ 等于零或 $\chi$。由命题 1.2 和定义 1.8，$p$ 处没有波前方向。以下令 $p=(0,y_0)$。

先排除切向分量不为零的频率 $\xi^0$，也就是 $\xi^0_2\ne0$ 的频率。取 $0<c<|\xi^0_2|/|\xi^0|$，则 $\Gamma=\{\xi:|\xi_2|>c|\xi|\}$ 是包含 $\xi^0$ 的开锥。对任一 $p$ 处的截断 $\chi$，在切向变量 $y=x_2$ 上分部积分 $N$ 次，得到
$$
(i\xi_2)^N\widehat{\chi u}(\xi)
=\int_0^\infty\int_{\mathbb R}
\partial_2^N\chi(t,y)e^{-i(t\xi_1+y\xi_2)}\,dy\,dt.
$$
这里对 $y$ 积分用的是整条实轴，紧支撑使边界项消失；跳跃所在的 $t=0$ 没有参与分部积分。右端不超过 $\|\partial_2^N\chi\|_{L^1}$。在锥内且 $|\xi|\ge1$ 时，除以 $|\xi_2|^N$ 就得到 $c^{-N}|\xi|^{-N}\|\partial_2^N\chi\|_{L^1}$ 的上界；$|\xi|<1$ 时用 $\|\chi\|_{L^1}$ 即可。像命题 1.2 的证明那样合并两段，便得到定义 1.7 的锥内快降。

再考虑法向 $\xi^0=(\xi^0_1,0)$，其中 $\xi^0_1\ne0$。这次要考虑任意截断，不能只用例题 1.6 的乘积窗。固定任一 $p$ 处的截断 $\chi$。对每个 $\eta\in\mathbb R$，令
$$
A_\eta(t)=\int_{\mathbb R}\chi(t,y)e^{-iy\eta}\,dy.
$$
由于 $\chi$ 紧支撑，积分可以在固定的有界 $y$ 区间上做，各阶 $t$ 导数可以移入积分，且 $A_\eta$ 在支撑的 $t$ 投影之外为零。因此 $A_\eta\in C_c^\infty(\mathbb R)$，并由 Fubini 定理得到
$$
\widehat{\chi u}(\tau,\eta)=\widehat{A_\eta H}(\tau).
$$

关键是找一个固定的 $\eta_*$ 使 $A_{\eta_*}(0)\ne0$。令 $g(y)=\chi(0,y)$，则 $g\in C_c^\infty(\mathbb R)$，并且在 $y_0$ 附近为 $1$。若 $A_\eta(0)=\widehat g(\eta)$ 对每个 $\eta$ 都为零，则它在 $\eta=0$ 的各阶导数也为零。因 $g$ 紧支撑，可在积分内求导，得到 $\int_{\mathbb R} y^k g(y)\,dy=0$（$k=0,1,\ldots$）。取一个包含 $\operatorname{supp}g$ 的闭区间 $I$。由《逼近论》定理 1.9 的 Bernstein 一致逼近（先把 $I$ 线性变换到 $[0,1]$），在 $I$ 上有实多项式 $p_j$ 一致趋于实函数 $g$。各矩为零说明 $\int_I p_jg=0$，而 $|\int_I(p_j-g)g|\le\|p_j-g\|_{\infty,I}\int_I|g|\to0$，于是 $\int_I g^2=0$。这与 $g$ 在 $y_0$ 附近恒为 $1$ 矛盾。选定所需的 $\eta_*$，再对 $A_{\eta_*}$ 用命题 1.5，就得到对充分大的 $|\tau|$，
$$
|\widehat{\chi u}(\tau,\eta_*)|\ge \frac{|A_{\eta_*}(0)|}{2|\tau|}.
$$
当 $\tau$ 与 $\xi^0_1$ 同号且 $|\tau|\to\infty$ 时，$(\tau,\eta_*)$ 的单位方向趋于 $\xi^0/|\xi^0|$。任何包含 $\xi^0$ 的开锥都包含这个单位向量及其邻近的单位向量，因而最终包含 $(\tau,\eta_*)$。上面的下界与锥内 $N=2$ 的估计矛盾，因为 $|(\tau,\eta_*)|\ge|\tau|$。截断和开锥都是任意取的，所以定义 1.8 将两个法向都纳入波前集。

**反例 1.11（单看射线会漏掉跳跃）。** 对命题 1.10 的 $u$，存在原点处的截断 $\chi$，使 $\widehat{\chi u}(\tau,0)=0$ 对所有 $\tau$ 成立，但 $\widehat{\chi u}$ 在包含任一法向的开锥内都不快降。

**证明。** 取零点处的截断 $a,b_0$，再取支撑在 $(2,3)$ 内、积分为 $1$ 的非负光滑函数 $h$。后者可用定义 1.1 后的构造先取一扇非负窗，再除以其正积分。令 $b=b_0-(\int b_0)h$，则 $b$ 在零点附近仍为 $1$，但 $\int b=0$。取 $\chi(x_1,x_2)=a(x_1)b(x_2)$。例题 1.6 的乘积公式只用了 Fubini 定理，在这里仍适用，故 $\widehat{\chi u}(\tau,0)=\widehat{aH}(\tau)\widehat b(0)=0$。然而，命题 1.10 说明没有任何截断能让法向所在的开锥快降。在该命题的证明里，这扇窗对应的 $\eta_*$ 必须非零：正对着法向的频率可以完全抵消，挨着法向走的频率 $(\tau,\eta_*)$ 却仍能检出台阶。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（点质量）。** 设 $n\ge1$，$\Omega\subset\mathbb R^n$ 为开集，$p\in\Omega$。点质量 $\delta_p$ 由 $\langle\delta_p,\varphi\rangle=\varphi(p)$ 定义。求 $\operatorname{WF}(\delta_p)$。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（函数连续，斜率却跳跃）。** 令 $v(t)=tH(t)$。证明对任意零点处的截断 $a$，当 $|\tau|\to\infty$ 时，
$$
\widehat{av}(\tau)=\frac{1}{(i\tau)^2}+O(|\tau|^{-3}).
$$
求 $\operatorname{WF}(v)$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（斜着放的台阶）。** 在 $\mathbb R^2$ 上令 $v(x_1,x_2)=H(x_1-x_2-1)$。通过平移与正交坐标变换，由命题 1.10 求 $\operatorname{WF}(v)$。写出局部化后的 Fourier 变换如何换坐标，并说明截断和开锥怎样对应。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（角点）。** 令 $v(x_1,x_2)=H(x_1)H(x_2)$。任取原点处的截断 $\chi$。对固定的 $\omega=(\omega_1,\omega_2)$，若 $\omega_1\omega_2\ne0$，证明
$$
\lim_{r\to+\infty}(ir\omega_1)(ir\omega_2)\widehat{\chi v}(r\omega)=1.
$$
用这个极限求原点处的全部波前方向，包括对坐标轴方向的判定。提示：在正象限的两个积分变量上分别做分部积分。

</div>
