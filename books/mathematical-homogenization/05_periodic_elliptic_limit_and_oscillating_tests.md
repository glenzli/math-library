# 第五章　从单胞到整块介质：振荡检验函数

现在给一块介质规定边界温度，并让内部有热源。单胞里的计算虽然已经给出了一个候选的有效矩阵，但在整块介质中，温度的斜率会随材料的排列迅速摆动。即便温度本身收敛，也不能把系数和梯度分别取弱极限之后再相乘：本来最重要的恰是二者在细尺度上彼此配合。这里反过来使用正确子：制造一个和真实温度不一样、却服从同一种无源守恒律的试验场。通过两个弱方程交换微观通量与试验场的梯度，就能算出极限通量到底对应哪一个矩阵。

## 5.1 周期振荡的平均值

宏观变量记为 $x$，胞变量为 $y$，周期尺度为 $\varepsilon>0$。本章宏观区域取开立方体 $\Omega=(0,1)^d$，胞仍为 $Y=(0,1)^d$；两个区域形状相同，但变量及作用不同。对于一个 $\mathbb Z^d$ 周期函数 $w$，用 $w^\varepsilon(x)=w(x/\varepsilon)$ 表示快速振荡版本。周期延拓按几乎处处相等理解；零测集的缩放仍是零测集。

**引理 5.1（有限尺度的周期平均）。** 若 $w$ 周期且 $w|_Y\in L^1(Y)$，则对每个 $\varphi\in C_c^\infty(\Omega)$，
$$
\int_\Omega w^\varepsilon(x)\varphi(x)\,\mathrm dx
\longrightarrow \langle w\rangle\int_\Omega\varphi(x)\,\mathrm dx
\qquad(\varepsilon\downarrow0).
$$
若 $w|_Y\in L^2(Y)$，则 $w^\varepsilon$ 一致有界于 $L^2(\Omega)$，并在此空间弱收敛到常函数 $\langle w\rangle$。向量情形可逐分量使用。

**证明。** 将 $\varphi$ 在 $\Omega$ 外部补为零，得到全空间的光滑紧支撑函数。用边长 $\varepsilon$ 的周期胞 $\varepsilon(k+Y)$ 分组，$k\in\mathbb Z^d$。每个完整小胞上 $w^\varepsilon-\langle w\rangle$ 的积分为零，因此可先从 $\varphi(x)$ 减去角点值 $\varphi(\varepsilon k)$，再对每格积分。换元得到每格误差至多
$$
\varepsilon^d\|w-\langle w\rangle\|_{L^1(Y)}
\sup_{x\in\varepsilon(k+Y)}|\varphi(x)-\varphi(\varepsilon k)|.
$$
紧支撑附近至多有 $C_\varphi\varepsilon^{-d}$ 个可能非零的格子（$0<\varepsilon\le1$）；每个上确界不超过 $\sqrt d\,\varepsilon\|\nabla\varphi\|_\infty$。相加后趋于零，得到第一式。若 $w\in L^2(Y)$，在每个小胞上 $|w^\varepsilon|^2$ 的积分是 $\varepsilon^d\|w\|_{L^2(Y)}^2$，而覆盖 $\Omega$ 只需至多 $C_d\varepsilon^{-d}$ 格，故有一致的 $L^2$ 界。用 $C_c^\infty(\Omega)$ 在 $L^2(\Omega)$ 中的稠密性和这个界，将已证的配对极限传给任意 $L^2$ 测试函数，即得弱收敛。仅 $L^1$ 的情形，这里没有断言对所有有界可测测试函数都成立。

## 5.2 微观方程的温度可以强收敛，通量暂不能识别

设 $A$ 满足第 4.1 节的对称和一致椭圆假设，记 $A_\varepsilon(x)=A(x/\varepsilon)$，给定 $f\in L^2(\Omega)$。用 $H^1_0(\Omega)$ 表示 $C_c^\infty(\Omega)$ 在 $H^1(\Omega)$ 中的闭包。齐次边界的微观弱解为 $u_\varepsilon\in H^1_0(\Omega)$，满足
$$
\int_\Omega A_\varepsilon\nabla u_\varepsilon\cdot\nabla v\,\mathrm dx
=\int_\Omega fv\,\mathrm dx\qquad(v\in H^1_0(\Omega)).
$$
后面也会用同一弱形式但把系数改成常矩阵 $A_{\rm hom}$。

**命题 5.2（一致能量界与紧性）。** 对每个 $\varepsilon>0$，微观弱解唯一存在，且 $\|\nabla u_\varepsilon\|_{L^2(\Omega)}\le\lambda^{-1}\|f\|_{L^2(\Omega)}$。对任一趋零的 $\varepsilon$ 序列，可抽取子列，使
$$
u_\varepsilon\rightharpoonup u\text{ 于 }H^1_0(\Omega),\qquad
u_\varepsilon\to u\text{ 于 }L^2(\Omega),\qquad
\sigma_\varepsilon:=A_\varepsilon\nabla u_\varepsilon
      \rightharpoonup \sigma\text{ 于 }L^2(\Omega;\mathbb R^d).
$$
并且 $\int_\Omega \sigma\cdot\nabla v=\int_\Omega fv$ 对每个 $v\in H^1_0(\Omega)$ 成立。

**证明。** 在单位立方体上，对 $v\in C_c^\infty(\Omega)$ 沿第一坐标从零面开始积分，再用 Cauchy–Schwarz 和 Fubini，给出 $\|v\|_2\le\|\partial_1 v\|_2\le\|\nabla v\|_2$；依闭包定义延拓至 $H^1_0$。故 $\int_\Omega A_\varepsilon\nabla u\cdot\nabla v$ 是与 $H^1_0$ 范数等价的 Hilbert 内积。右端是此内积下的有界线性泛函，Hilbert 空间的 Riesz 表示定理给出唯一解。以 $v=u_\varepsilon$ 测试，并用 Poincaré 界得
$$
\lambda\|\nabla u_\varepsilon\|_2^2
\le \|f\|_2\|u_\varepsilon\|_2\le\|f\|_2\|\nabla u_\varepsilon\|_2.
$$
若梯度为零，结论直接成立；否则除以其范数即得一致界。$|\sigma_\varepsilon|\le\Lambda|\nabla u_\varepsilon|$ 也给出通量的一致界。用 Hilbert 空间有界序列的弱子列紧性，可沿子列得到两个弱极限。

这里的强紧性可以直接用第 4 章的立方体估计。将 $\Omega$ 等分成边长 $1/M$ 的小立方体，在每格取平均，记作 $G_M v$。对 $v\in H^1_0(\Omega)$，把光滑紧支撑逼近的限制带到各小立方体，由引理 4.1 相加，
$$
\|v-G_Mv\|_2\le \sqrt d\,M^{-1}\|\nabla v\|_2 .
$$
对每个整数 $M$，这些平均落在一个有限维空间且一致有界；给 $M=1,2,\ldots$ 逐个抽取并取对角子列，所有 $G_Mu_\varepsilon$ 都在对应空间中收敛。固定误差容许量，先取足够大的 $M$ 使一致的网格平均误差小，再在这个子列的尾部比较两个格平均，就知 $u_\varepsilon$ 在 $L^2$ 中 Cauchy。它的强极限必与先前弱的 $u$ 相同。最后，在微观方程中只固定测试 $v$ 而对通量取弱极限，就得到所述守恒关系。

还不能直接写 $\sigma=\langle A\rangle\nabla u$。目前只有 $A_\varepsilon$ 的配对收敛和 $\nabla u_\varepsilon$ 的弱收敛；两者都带振荡，乘积的信息不在各自的弱极限里。接下来的试验场保留了这段耦合。

## 5.3 振荡试验场可以换边积分

令 $e_i$ 是第 $i$ 个坐标方向，取第 4 章的 $\chi_{e_i}$，缩写为 $\chi_i$；对应微观通量为 $q_i(y)=A(y)(e_i+\nabla\chi_i(y))$。定义仿射校正场
$$
w_i^\varepsilon(x)=x_i+\varepsilon\chi_i(x/\varepsilon).
$$
对 $\chi_i$ 的光滑周期逼近，可以先逐项写出缩放后的导数，再由引理 5.1 证明中的胞覆盖估计传到 $H^1(\Omega)$。所以
$$
w_i^\varepsilon\to x_i\text{ 于 }L^2(\Omega),\qquad
\nabla w_i^\varepsilon=e_i+(\nabla_y\chi_i)(x/\varepsilon),\qquad
A_\varepsilon\nabla w_i^\varepsilon=q_i^\varepsilon.
$$
第一式用 $\|\varepsilon\chi_i(x/\varepsilon)\|_2\le C_d\varepsilon\|\chi_i\|_{L^2(Y)}$，而梯度中没有小因子 $\varepsilon$。这正是它能模拟微观梯度又不妨碍温度极限的原因。

胞弱方程使周期延拓后的 $q_i$ 在全空间分布意义下散度为零。确切地说，对全空间光滑紧支撑测试函数 $\psi$，将其所有整数平移在胞内相加，得到光滑周期函数 $\sum_{k\in\mathbb Z^d}\psi(y+k)$；紧支撑保证对胞附近只需有限项。由胞方程和逐格换元，$\int_{\mathbb R^d}q_i\cdot\nabla\psi=0$。再用缩放换元，得到 $\int_\Omega q_i^\varepsilon\cdot\nabla v=0$ 对 $v\in C_c^\infty(\Omega)$ 成立；因 $q_i^\varepsilon\in L^2(\Omega)$，由定义中的稠密性也对 $H^1_0(\Omega)$ 成立。引理 5.1 进一步给出 $q_i^\varepsilon\rightharpoonup\langle q_i\rangle=A_{\rm hom}e_i$ 于 $L^2$。

**定理 5.3（周期椭圆方程的有效极限）。** 在命题 5.2 的假设下，$u_\varepsilon$ 的整个族在 $H^1_0(\Omega)$ 中弱收敛、在 $L^2(\Omega)$ 中强收敛到唯一的均匀化解 $u_0$，后者满足
$$
\int_\Omega A_{\rm hom}\nabla u_0\cdot\nabla v\,\mathrm dx
=\int_\Omega fv\,\mathrm dx\qquad(v\in H^1_0(\Omega)).
$$
微观通量 $\sigma_\varepsilon$ 在 $L^2(\Omega;\mathbb R^d)$ 中弱收敛到 $A_{\rm hom}\nabla u_0$。

**证明。** 先沿命题 5.2 的一个收敛子列。固定 $i$ 及 $\varphi\in C_c^\infty(\Omega)$，考虑
$$
I_\varepsilon=\int_\Omega\varphi\,\sigma_\varepsilon\cdot\nabla w_i^\varepsilon\,\mathrm dx.
$$
用 $\varphi w_i^\varepsilon$ 测试微观方程，这是 $H^1_0$ 函数：对 $\chi_i$ 的光滑周期逼近乘上 $\varphi$，就通过紧支撑的光滑函数得到它。由乘积求导和弱方程，
$$
I_\varepsilon=\int_\Omega f\varphi w_i^\varepsilon-\int_\Omega w_i^\varepsilon\,\sigma_\varepsilon\cdot\nabla\varphi
\;\longrightarrow\;
\int_\Omega f\varphi x_i-\int_\Omega x_i\,\sigma\cdot\nabla\varphi
=\int_\Omega\varphi\,\sigma\cdot e_i .
$$
极限用 $w_i^\varepsilon\to x_i$ 于 $L^2$、$\sigma_\varepsilon\rightharpoonup\sigma$ 于 $L^2$ 以及极限通量的守恒；最后一步用 $x_i\varphi$ 作宏观测试。一般地，强收敛的一项和有界弱收敛的一项作 $L^2$ 配对，极限就是两者极限的配对：先减去强项的极限，用 Cauchy–Schwarz 控制差，再用弱收敛。

另一方面，利用 $A_\varepsilon$ 的对称性，同一积分等于 $\int_\Omega\varphi\,q_i^\varepsilon\cdot\nabla u_\varepsilon$。在无散方程中以 $\varphi u_\varepsilon$ 作测试（由乘上紧支撑光滑函数保持 $H^1_0$），换边后得
$$
I_\varepsilon=-\int_\Omega u_\varepsilon\,q_i^\varepsilon\cdot\nabla\varphi
\ \longrightarrow\
-\int_\Omega u\,(A_{\rm hom}e_i)\cdot\nabla\varphi
=\int_\Omega\varphi\,(A_{\rm hom}e_i)\cdot\nabla u .
$$
这里用温度的强 $L^2$ 收敛和快速胞通量的弱收敛。比较两个极限，且 $\varphi$ 任意，得 $\sigma\cdot e_i=(A_{\rm hom}e_i)\cdot\nabla u$ 几乎处处。所有 $i$ 合起来，由 $A_{\rm hom}$ 对称，$\sigma=A_{\rm hom}\nabla u$。代入命题 5.2 的守恒关系即得所述宏观方程。

由定理 4.2，$A_{\rm hom}$ 对称正定；命题 5.2 中相同的 Hilbert 内积论证给出宏观解唯一。所以任意趋零序列抽出的收敛子列，极限都必须是同一个 $(u_0,A_{\rm hom}\nabla u_0)$。若强收敛结论不成立，可取一个范数距离始终离零有正下界的序列，和再抽子列相矛盾。对每个弱测试配对也可用同一反证，故各结论对整个族成立。

## 5.4 能量收敛并不等于梯度强收敛

**推论 5.4（总能量和内点能量的极限）。** 在定理 5.3 的假设下，
$$
\int_\Omega \nabla u_\varepsilon\cdot A_\varepsilon\nabla u_\varepsilon
\longrightarrow
\int_\Omega \nabla u_0\cdot A_{\rm hom}\nabla u_0 .
$$
若给定 $\varphi\in C_c^\infty(\Omega)$，则在两个被积式都乘同一个 $\varphi$ 后，仍有对应极限。

**证明。** 全局式由在微观、宏观方程分别以 $u_\varepsilon$、$u_0$ 测试得到，等式两边分别等于 $\int_\Omega fu_\varepsilon$、$\int_\Omega fu_0$，由强 $L^2$ 收敛得极限。局部式用 $\varphi u_\varepsilon$ 作测试，得到
$$
\int_\Omega\varphi\,\nabla u_\varepsilon\cdot A_\varepsilon\nabla u_\varepsilon
=\int_\Omega f\varphi u_\varepsilon
-\int_\Omega u_\varepsilon\,\sigma_\varepsilon\cdot\nabla\varphi.
$$
第一项由温度强收敛、第二项由温度强收敛和通量弱收敛分别取极限；宏观方程中用 $\varphi u_0$ 测试可将极限写为相应的宏观局部能量。

这个结论控制的是随 $\varepsilon$ 改变的能量，不是 $\|\nabla u_\varepsilon-\nabla u_0\|_2$。在一个方向上，材料一层导热强、一层导热弱时，即使宏观温度曲线光滑，真正的局部斜率也仍要随层调整。练习 5.2 会把这样一个反例的梯度误差算成具体常数；练习 5.5 则说明如何在有额外内点光滑性时，把该保留的振荡加回梯度，再证明一个局部强极限。

振荡检验函数的经典处理可参阅 Grégoire Allaire 的 [周期均匀化讲义](https://www.cmap.polytechnique.fr/~allaire/homog/lect1.pdf) 第 1.3.1 节、定理 1.3.1。本章在立方体、实对称系数和固定 $L^2$ 热源的范围内给出证明；没有对任意非周期材料、粗糙边界或收敛速度作同样断言。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 在一维，设 $g$ 是 $L^1(0,1)$ 的零均值周期函数，令 $G(y)=\int_0^y g(t)\,\mathrm dt$ 并作周期延拓。对 $\varphi\in C^1([0,1])$，证明
$$
\left|\int_0^1g(x/\varepsilon)\varphi(x)\,\mathrm dx\right|
\le\varepsilon\|G\|_\infty\bigl(|\varphi(1)|+\|\varphi'\|_{L^1(0,1)}\bigr).
$$
若 $1/\varepsilon$ 是整数，如何改进右端？

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 设 $\Omega=(0,1)$、$f=1$，系数 $a$ 在前半胞取 $1$、后半胞取 $4$，以 $1$ 为周期。取 $\varepsilon=1/N$（$N$ 为正整数）及两端零温度。写出微观通量 $\sigma_\varepsilon=C_\varepsilon-x$ 的常数 $C_\varepsilon$，求 $u_0$，并证明 $\lim_{N\to\infty}\|u_\varepsilon'-u_0'\|_2^2=3/256$。这与推论 5.4 矛盾吗？

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 将材料改为 $A(x/\varepsilon+\theta_\varepsilon)$，其中每个 $\theta_\varepsilon\in\mathbb R^d$ 都可任意指定，不一定收敛。证明确定的均匀化矩阵不变，定理 5.3 的全部极限仍成立。说明对相位一致的周期平均究竟在哪一步用到。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 设在定理 5.3 的同一微观系数上，另给一个固定热源 $\widetilde f\in L^2(\Omega)$，解记为 $\widetilde u_\varepsilon$、$\widetilde u_0$。证明混合耗散满足
$$
\int_\Omega\nabla u_\varepsilon\cdot A_\varepsilon\nabla\widetilde u_\varepsilon
\longrightarrow \int_\Omega\nabla u_0\cdot A_{\rm hom}\nabla\widetilde u_0.
$$
先用微观弱方程直接证明，再用推论 5.4 和线性叠加核对一次。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 在定理 5.3 的条件下再假设 $u_0$ 在 $\Omega$ 内光滑。设 $\varphi\in C_c^\infty(\Omega)$、$\varphi\ge0$，并令
$$
G_\varepsilon(x)=\sum_i\partial_i u_0(x)(e_i+\nabla_y\chi_i(x/\varepsilon)).
$$
只在测试函数支撑附近使用这个场。证明
$$
\int_\Omega\varphi\,|\nabla u_\varepsilon-G_\varepsilon|^2\,\mathrm dx\longrightarrow0 .
$$
提示：先用 $A_\varepsilon$ 量误差；平方中的三项分别使用局部能量极限、定理 5.3 证明中的 $I_\varepsilon$ 与引理 5.1 的 $L^1$ 情形。不要把结论改成无修正的梯度全局强收敛。

</div>
