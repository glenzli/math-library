# 第八章　弱导数与 Sobolev 空间

一根弦的位移可以有折角，譬如 $u(x)=|x|$。在折角两侧，斜率分别是 $-1$ 和 $1$；在折角处没有经典导数，但这并不妨碍我们计算斜率的平方积分。若把折角换成断开的台阶，情形却不同：台阶两侧的斜率都是零，直接使用几乎处处的经典导数，会把整次跳跃都抹掉。怎样定义导数，既允许折角，又不会漏掉跳跃？

[第六章](06_weak_dirichlet_problem_on_an_interval.md)从一维零边界能量出发，已经用到了分部积分的测试等式。本章把这条等式本身作为导数的定义，先确定它是否能唯一地读出一个函数，再研究带有这种导数的函数怎样形成完备空间、怎样被磨光，以及零边界条件要另外放在哪里。

## 8.1 先把导数移给测试函数

本章取实值函数，$\Omega$ 是 $\mathbb R^d$ 中非空开集，$d\ge1$，积分取 Lebesgue 意义。$L^p_{\mathrm{loc}}(\Omega)$ 表示在每个包含于 $\Omega$ 的紧集上具有有限 $p$ 次积分的可测函数，按几乎处处相等识别；这里先取 $1\le p<\infty$。$C_c^\infty(\Omega)$ 表示支撑紧且包含于 $\Omega$ 的光滑函数，称为测试函数。

**定义 8.1（弱偏导数）。** 给定 $u,g\in L^1_{\mathrm{loc}}(\Omega)$ 和 $1\le j\le d$。若
$$
\int_\Omega u(x)\,\partial_j\varphi(x)\,dx
=-\int_\Omega g(x)\varphi(x)\,dx
\qquad\text{对所有 }\varphi\in C_c^\infty(\Omega),
$$
就说 $g$ 是 $u$ 的第 $j$ 个弱偏导数。在下面证明唯一性之后，将它记为 $D_j u$。

若 $u\in C^1(\Omega)$，经典偏导数满足该式。事实上 $u\varphi$ 可以在 $\Omega$ 外延为零，得到整个空间上的紧支撑 $C^1$ 函数；沿第 $j$ 个坐标积分其偏导，总值为零。展开乘积导数，就得到定义中的等式。在这个论证里，测试函数负责消掉边界项；未知函数 $u$ 没有被要求在边界为零。

**例 8.2（折角留下斜率，跳跃留下一个点值）。** 在 $(-1,1)$ 中，$u(x)=|x|$ 的弱导数是 $-1$ 于 $x<0$、$1$ 于 $x>0$。分两段积分时，中点端项都因 $u(0)=0$ 而消失。相反，若 $u=0$ 于 $x<0$、$u=1$ 于 $x>0$，则对每个测试函数，
$$
-\int_{-1}^1 u(x)\varphi'(x)\,dx
=-\int_0^1\varphi'(x)\,dx=\varphi(0).
$$
该右端不能写成 $\int g\varphi$，其中 $g\in L^1_{\mathrm{loc}}(-1,1)$。若能，取 $\varphi_n$ 在 $0$ 处等于 $1$、介于 $0$ 和 $1$ 之间、支撑缩到 $(-1/n,1/n)$，例如把一个固定的光滑峰缩小。则
$$
\left|\int_{-1}^1g\varphi_n\right|\le\int_{-1/n}^{1/n}|g|\longrightarrow0
$$
（由支配收敛），却又应等于 $1$。所以台阶没有由局部可积函数表示的弱导数，尽管它的经典导数几乎处处为零。

## 8.2 用小范围平均读出函数

取非负光滑函数 $\rho$，支撑在 $\mathbb R^d$ 的闭单位球内，且 $\int_{\mathbb R^d}\rho=1$。例如可以让 $\rho$ 在 $|x|<1$ 时正比于 $\exp(-1/(1-|x|^2))$，在球外取零；趋向球面时指数衰减快过任意幂，因而逐级求导后的各项都趋零。对 $\varepsilon>0$ 记 $\rho_\varepsilon(x)=\varepsilon^{-d}\rho(x/\varepsilon)$。若 $u\in L^1_{\mathrm{loc}}(\Omega)$，在 $\operatorname{dist}(x,\mathbb R^d\setminus\Omega)>\varepsilon$ 的点定义
$$
u_\varepsilon(x)=\int_\Omega \rho_\varepsilon(x-y)u(y)\,dy.
$$
若 $\Omega=\mathbb R^d$，对空补集的距离视为 $+\infty$。这个平均只用到以 $x$ 为心、半径 $\varepsilon$ 的闭球内的值，称为磨光。对这样的 $x$，选其一个稍小的开邻域，使核的支撑一直留在 $\Omega$ 内某个固定紧集中。各阶核导数在该紧集上有界，故差商可逐阶用支配收敛传入积分；从而 $u_\varepsilon$ 光滑，求导可直接作用于核。

**引理 8.3（平移连续与磨光逼近）。** 若 $f\in L^p(\mathbb R^d)$、$1\le p<\infty$，令 $\tau_h f(x)=f(x-h)$，则 $\|\tau_h f-f\|_p\to0$（$h\to0$），且 $\|f_\varepsilon-f\|_p\to0$（$\varepsilon\downarrow0$）。若 $f\in L^p_{\mathrm{loc}}(\Omega)$，则后一结论在每个闭包紧且包含于 $\Omega$ 的开子集 $V$ 上以 $L^p(V)$ 范数成立。

**证明。** 先用有限测度支撑的简单函数逼近 $f$；这项 $L^p$ 稠密性见《测度与积分》第十一章命题 11.6。再把其中的每个有限测度集 $E$ 逼近为有限个有界矩形的并。具体地，由 Lebesgue 外测度的矩形覆盖定义，给定 $\eta>0$，可用总容积小于 $|E|+\eta$ 的可数个有界矩形覆盖 $E$。它们的并在 $E$ 外的测度小于 $\eta$；取前面有限个，使剩余矩形的总容积小于 $\eta$，则这有限并与 $E$ 的对称差测度小于 $2\eta$。指标函数在 $L^p$ 中的距离就是对称差测度的 $1/p$ 次幂。

平移小量 $h$ 时，一个有界矩形与其平移的交集，沿每个方向的边长趋向原来边长；其对称差的测度因此趋零。有限并的对称差包含于各矩形对称差的并，这个结论也成立。于是这些矩形并的指标函数的任意有限线性组合都满足平移连续。平移保持 $L^p$ 范数；若这样的函数 $g$ 逼近 $f$，则
$$
\|\tau_h f-f\|_p\le 2\|f-g\|_p+\|\tau_h g-g\|_p.
$$
先把 $\|f-g\|_p$ 压小，再令 $h\to0$，得到第一条结论。

由于 $\rho_\varepsilon\ge0$ 且积分为 $1$，Jensen 不等式与 Tonelli 定理给出
$$
\begin{aligned}
\|f_\varepsilon-f\|_p^p
&\le \int_{\mathbb R^d}\rho_\varepsilon(h)
       \|\tau_h f-f\|_p^p\,dh\\
&\le \sup_{|h|\le\varepsilon}\|\tau_h f-f\|_p^p
\longrightarrow0.
\end{aligned}
$$
这里也可由 Hölder 得到第一步的加权幂估计，$p=1$ 时用积分三角不等式。最后，若 $\overline V$ 紧且包含于 $\Omega$，对它的一个足够小的闭邻域 $K\subset\Omega$，将 $f\mathbf1_K$ 在 $\mathbb R^d$ 上以零补齐。这个全域函数属于 $L^p$，且当 $\varepsilon$ 足够小时，在 $V$ 上它及其磨光分别等于 $f$ 及 $f_\varepsilon$。全域结论给出所需的局部收敛。

**推论 8.4（测试唯一性与磨光交换）。** 对固定 $u$ 与 $j$，定义 8.1 中的弱偏导数至多有一个几乎处处等价类。若 $u$ 的弱偏导数为 $g=D_j u$，则磨光后
$$
\partial_j u_\varepsilon(x)=g_\varepsilon(x)
$$
在 $\operatorname{dist}(x,\mathbb R^d\setminus\Omega)>\varepsilon$ 上成立。

**证明。** 若 $g_1,g_2$ 均满足定义，$w=g_1-g_2$ 对任何测试函数的积分配对均为零。取 $\varphi(y)=\rho_\varepsilon(x-y)$，在所述的 $x$ 上它确是测试函数，故 $w_\varepsilon(x)=0$。引理 8.3 以 $p=1$ 给出 $w_\varepsilon\to w$ 于每个 $V$ 的 $L^1$，所以 $w=0$ 几乎处处。这里可以取以有理数据描述且闭包含于 $\Omega$ 的可数个开球覆盖 $\Omega$，从而把各局部的零测例外合并为一个零测集。这个论证也证明：凡与所有测试函数积分配对为零的局部可积函数，就几乎处处为零。

再对 $u_\varepsilon$ 求导，利用核的关系 $\partial_{x_j}\rho_\varepsilon(x-y)=-\partial_{y_j}\rho_\varepsilon(x-y)$：
$$
\partial_j u_\varepsilon(x)
=-\int_\Omega u(y)\partial_{y_j}\rho_\varepsilon(x-y)\,dy
=\int_\Omega g(y)\rho_\varepsilon(x-y)\,dy=g_\varepsilon(x).
$$
最后一个积分恒等式正是弱导数用这个测试函数得到的等式。

## 8.3 函数和梯度要一起收敛

**定义 8.5（Sobolev 空间）。** 对 $1\le p<\infty$，令
$$
W^{1,p}(\Omega)=
\{u\in L^p(\Omega):D_j u\text{ 存在且 }D_j u\in L^p(\Omega),\ 1\le j\le d\},
$$
赋范数
$$
\|u\|_{W^{1,p}}
=\left(\|u\|_p^p+\sum_{j=1}^d\|D_j u\|_p^p\right)^{1/p}.
$$
记 $H^1(\Omega)=W^{1,2}(\Omega)$。$W^{1,p}_0(\Omega)$ 则定义为 $C_c^\infty(\Omega)$ 在 $W^{1,p}$ 范数下的闭包。下标 $0$ 增加了一个逼近条件，并不包含在弱导数的定义中。

**定理 8.6（完备性）。** $W^{1,p}(\Omega)$ 是 Banach 空间，$H^1(\Omega)$ 是 Hilbert 空间，后者的内积为
$$
\langle u,v\rangle_{H^1}=\int_\Omega uv+\sum_{j=1}^d\int_\Omega D_j u\,D_j v.
$$

**证明。** 弱偏导的定义与唯一性给出线性，所以所写范数是把 $u$ 和它的各个弱偏导列成分量后，继承的乘积空间范数。若 $(u_n)$ 在此范数下是 Cauchy 列，则由 $L^p$ 完备性，存在 $u,g_1,\ldots,g_d\in L^p(\Omega)$ 使 $u_n\to u$、$D_j u_n\to g_j$ 于 $L^p$。固定测试函数 $\varphi$。它与 $\partial_j\varphi$ 有界且紧支撑，故均在 Hölder 的共轭空间 $L^q$ 中，其中 $1/p+1/q=1$，$p=1$ 时取 $q=\infty$。于是可在
$$
\int_\Omega u_n\partial_j\varphi=-\int_\Omega D_j u_n\,\varphi
$$
中取极限，得到 $D_j u=g_j$。这说明 $u$ 属于该空间，且 $u_n\to u$ 于 Sobolev 范数。$p=2$ 时所写内积的诱导范数正是该完备范数。

**命题 8.7（全空间的光滑紧支撑逼近）。** 对 $1\le p<\infty$，$C_c^\infty(\mathbb R^d)$ 在 $W^{1,p}(\mathbb R^d)$ 中稠密。

**证明。** 先截断，再磨光。取 $0\le\chi\le1$ 的光滑截断，$\chi=1$ 于闭单位球，$\chi=0$ 于半径 $2$ 的球之外。例如可将半径 $3/2$ 球的指标函数用半径 $1/4$ 的核磨光。令 $\chi_R(x)=\chi(x/R)$，$R\ge1$。在弱导数的等式里用 $\chi_R\varphi$ 作测试函数，再展开经典测试函数的乘积导数，可得
$$
D_j(\chi_R u)=\chi_R D_j u+u\,\partial_j\chi_R.
$$
由支配收敛，$(\chi_R-1)u\to0$ 与 $(\chi_R-1)D_j u\to0$ 于 $L^p$；又有 $\|u\,\partial_j\chi_R\|_p\le R^{-1}\|\partial_j\chi\|_\infty\|u\|_p\to0$。所以 $\chi_R u\to u$ 于 $W^{1,p}$。

固定 $R$，磨光 $(\chi_R u)_\varepsilon$ 既光滑又紧支撑（支撑至多向外扩张 $\varepsilon$）。引理 8.3 与推论 8.4 分别给出它及各个导数的 $L^p$ 收敛，故 $(\chi_Ru)_\varepsilon\to\chi_Ru$ 于 $W^{1,p}$。对任给误差，先选 $R$ 压低截断误差，再选 $\varepsilon$ 压低磨光误差，就证明了稠密性。

在一般开集上，推论 8.4 仍给出离边界正距离处的磨光逼近；但把紧支撑逼近直接推广到所有 $W^{1,p}(\Omega)$ 会出错。即使在一个有界区间，常函数 $1$ 也不能在 Sobolev 范数下用紧支撑函数逼近。下一节可以直接从端点值看出原因。

## 8.4 一维可以真正读出端点

**定理 8.8（区间上的实现与零边界）。** 设 $-\infty<a<b<\infty$，$I=(a,b)$，$1\le p<\infty$。每个 $u\in W^{1,p}(I)$ 都有唯一连续到 $[a,b]$ 的代表，且可写成
$$
u(x)=c+\int_a^x g(t)\,dt,\qquad g=D_1u\in L^p(I).
$$
反过来，此形式给出 $W^{1,p}(I)$ 的元素。于是端点值是明确定义的，并且
$$
W^{1,p}_0(I)=\{u\in W^{1,p}(I):u(a)=u(b)=0\}.
$$

**证明。** 有界区间上 $g\in L^p$ 蕴含 $g\in L^1$，所以 $U(x)=\int_a^x g(t)\,dt$ 是绝对连续函数。对任一测试函数，Fubini 定理给出
$$
\int_a^b U(x)\varphi'(x)\,dx
=\int_a^b g(t)\left(\int_t^b\varphi'(x)\,dx\right)dt
=-\int_a^b g(t)\varphi(t)\,dt .
$$
这里 Fubini 可用，因为 $g$ 可积、$\varphi'$ 有界且区间有界。$U$ 连续有界，所以属于 $L^p(I)$。加上常数不改变弱导数，已证明反方向。

若 $u$ 的弱导数为 $g$，则 $w=u-U$ 满足 $\int w\varphi'=0$。取一个积分为 $1$ 的测试函数 $\eta$。对任意测试函数 $\psi$，函数
$$
x\longmapsto\int_a^x\left(\psi(t)-\left(\int_a^b\psi(s)\,ds\right)\eta(t)\right)dt
$$
也是测试函数，因为括号内光滑、紧支撑且总积分为零。把它代作 $\varphi$，得到 $\int w\psi=c\int\psi$，其中 $c=\int w\eta$。由推论 8.4 的测试唯一性，$w=c$ 几乎处处，所以得到所求形式。两个连续代表若在一点不同，就会在一段正长度的区间内不同，故连续代表唯一。

再证端点条件。记 $\ell=b-a$。对任意 $x\in I$，$|u(a)|\le |u(x)|+\int_a^b|g|$。对 $x$ 取平均，再用 Hölder，
$$
|u(a)|\le\ell^{-1/p}\|u\|_p+\ell^{1-1/p}\|g\|_p.
$$
同样的界也适用于 $u(b)$。因此取端点值是 Sobolev 范数下的连续线性运算；若 $u$ 是紧支撑函数的 Sobolev 极限，它的两个端点值都为零。

反过来，设 $u(a)=u(b)=0$，则 $c=0$、$\int_a^b g=0$。先将 $g$ 截在离端点正距离的闭子区间，再用引理 8.3 磨光，核半径选得小于该支撑到边界的距离。截断用支配收敛逼近 $g$，磨光在 $L^p$ 中逼近各截断，故可取 $\psi_n\in C_c^\infty(I)$ 使 $\psi_n\to g$ 于 $L^p$。令 $h_n=\psi_n-(\int_a^b\psi_n)\eta$。由 $\int_a^b g=0$ 与 Hölder，$\int\psi_n\to0$，所以 $h_n\to g$，且每个 $h_n$ 总积分为零。于是 $u_n(x)=\int_a^x h_n(t)\,dt$ 在两端的邻域内都为零，是测试函数。它的弱导数为 $h_n$，而 $\sup_{[a,b]}|u_n-u|\le\ell^{1-1/p}\|h_n-g\|_p$，故 $u_n\to u$ 于 Sobolev 范数。这证明了另一包含关系。

取 $p=2$ 就得到第六章命题 6.4 中零端点的同一函数类；在这个类上，因为 $\|u\|_2\le\ell\|u'\|_2$，第六章的能量范数和本章的 $H^1$ 范数等价。常函数 $1$ 属于 $W^{1,p}(I)$、弱导数为零，却不属于 $W^{1,p}_0(I)$，因为它的两个端点值不是零。换成更一般的域时，零边界空间仍由闭包定义；将它与某种逐点或边界意义的取值等同，需要另外证明迹定理。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1（端点虽为零，梯度还能不能积分）。** 在 $I=(0,1)$ 取 $u_\alpha(x)=x^\alpha(1-x)$，其中 $\alpha>0$。对任意 $1\le p<\infty$，确定 $u_\alpha$ 属于 $W^{1,p}(I)$ 的充要条件，并判断在可行条件下它是否属于 $W^{1,p}_0(I)$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2（二维对数奇点）。** 在 $\mathbb R^2$ 的开单位圆盘内，令 $u(x)=\log|x|$，在原点任赋有限值。证明它有局部可积的弱梯度 $x/|x|^2$，并确定 $u\in W^{1,p}$ 的全部有限 $p\ge1$。在穿孔圆盘上分部积分时，要检查缩小内圆所留下的边界项。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3（零延拓会不会在两端造出跳跃）。** 令 $u\in W^{1,p}(a,b)$，$1\le p<\infty$，把它在 $(a,b)$ 之外以零延拓，得到 $\widetilde u$。对任意 $\varphi\in C_c^\infty(\mathbb R)$，用 $u(a),u(b)$ 和 $g=D_1u$ 写出 $-\int_{\mathbb R}\widetilde u\,\varphi'$。由此证明 $\widetilde u\in W^{1,p}(\mathbb R)$ 当且仅当 $u\in W^{1,p}_0(a,b)$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4（为什么不能随便取 $p=\infty$）。** 在 $(-1,1)$ 取 $u(x)=|x|$。将 $W^{1,\infty}$ 用同一个测试等式定义，只要求函数与弱导数本质有界。证明 $u$ 属于这个空间，但对任意光滑函数 $v$ 都有 $\|v'-D_1u\|_{L^\infty}\ge1$。再给出一个对每个有限 $p\ge1$ 都在 $W^{1,p}$ 范数下收敛到 $u$ 的光滑函数列。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5（取正部如何影响弱导数）。** 设 $u\in W^{1,p}(a,b)$，$1\le p<\infty$，定义 $u_+(x)=\max(u(x),0)$。证明 $u_+\in W^{1,p}(a,b)$ 且
$$
D_1u_+=\mathbf1_{\{u>0\}}D_1u\qquad\text{几乎处处}.
$$
若 $u\in W^{1,p}_0(a,b)$，再证明 $u_+$ 也属于该零边界空间。提示：使用定理 8.8 的绝对连续代表，考虑 $u$ 的零点处导数何时可能非零。

</div>
