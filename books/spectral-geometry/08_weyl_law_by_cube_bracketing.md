# 第八章　立方体夹逼与 Dirichlet Weyl 律

高频谱计数的主阶由区域体积控制。本章先利用格点计数计算立方体的谱渐近，再通过 Dirichlet–Neumann 夹逼证明边界为零测集的有界开集上的 Dirichlet Weyl 律，并由计数主项导出热迹渐近。

关键是把两个尺度分开。先固定方块大小，把频率门槛推高；等每个方块的谱有了稳定的主项，再缩小方块，消去靠边的那一层体积。这样不需要知道曲边鼓面的特征函数，也能求出谱表增长的首项常数。

## 8.1 立方体谱的格点渐近

本章取整数 $d\ge2$，记 $\omega_d$ 为 $\mathbb R^d$ 中单位球的体积。设 $Q$ 是边长为 $a>0$ 的开立方体。取 $\mathbb N_+=\{1,2,\ldots\}$、$\mathbb N_0=\{0,1,2,\ldots\}$。

**命题 8.1（立方体的谱计数）。** 对 $Q$ 的 Dirichlet 与 Neumann 问题，按重数排列的特征值均为
$$
\lambda_{\mathbf n}=\frac{\pi^2}{a^2}|\mathbf n|^2,
$$
其中 Dirichlet 的 $\mathbf n$ 遍历 $\mathbb N_+^d$，Neumann 的 $\mathbf n$ 遍历 $\mathbb N_0^d$，每个指标各贡献一次。令 $c_d=\omega_d/(2\pi)^d$。对 $\Lambda\ge0$，
$$
N_Q^B(\Lambda)=c_d a^d\Lambda^{d/2}
+O_d\big((1+a\sqrt{\Lambda})^{d-1}\big),\qquad B\in\{\mathrm D,\mathrm N\}. \tag{8.1}
$$
这里的误差常数只依赖 $d$，不依赖 $a,\Lambda$。

**证明。** 平移不改变质量和能量，故只需考虑 $Q=(0,a)^d$。把第一章的一维正弦或余弦特征函数分别在各坐标相乘，便得到上述候选谱。对 Dirichlet 的乘积，每个坐标端点处函数值为零。沿立方体各面作厚度 $\delta$ 的光滑截断，截断导数至多为 $C/\delta$，而乘积函数在相应带内的绝对值至多为 $C'\delta$。因此截断造成的函数差及梯度差都在 $L^2$ 中趋零：它们只支撑在体积 $O(\delta)$ 的带内，且一致有界。由此乘积属于 $H^1_0(Q)$。对内部光滑紧支撑的测试函数积分分部，再取 $H^1_0$ 闭包，即得弱特征等式。对 Neumann 的余弦乘积，各面法向导数为零，先对闭立方体上光滑的测试函数积分分部，再用《偏微分方程》引理 10.1 的光滑逼近延到 $H^1(Q)$，可得同一等式。引理可通过伸缩和平移用于任意边长。

每个方向的一维系在 $L^2(0,a)$ 中完备。用 Fubini 定理逐个变量取 Fourier 系数，正如第三章处理矩形那样，可得各乘积系分别在 $L^2(Q)$ 中完备。于是没有遗漏的弱特征值：将任何特征函数同这些乘积测试，只有相同特征值对应的系数可能非零。计重方式因而正如所述。

设 $r=a\sqrt{\Lambda}/\pi$，$K_d(r)=\#\{\mathbf n\in\mathbb Z^d:|\mathbf n|\le r\}$。在这些格点周围画边长为 $1$ 的立方体，内部两两不交。令 $\delta_d=\sqrt d/2$。它们的并包含半径 $(r-\delta_d)_+=\max(r-\delta_d,0)$ 的球，并包含在半径 $r+\delta_d$ 的球内：对上界用三角不等式，对下界把每个坐标舍入到最近整数，得到的格点离原点不超过 $r$。故
$$
\omega_d(r-\delta_d)_+^d\le K_d(r)\le \omega_d(r+\delta_d)^d.
$$
展开幂次，得 $K_d(r)=\omega_d r^d+O_d((1+r)^{d-1})$。坐标至少一个为零的格点最多有 $d(2\lfloor r\rfloor+1)^{d-1}$ 个。除去它们，其余格点按符号分成等大的 $2^d$ 组，其中全正的一组给出 Dirichlet 计数；Neumann 计数只另外包括落在坐标面上的非负格点。代回 $r$ 即得式（8.1），体积主项的系数为 $c_d a^d$。

## 8.2 一般开集的立方体夹逼

**定理 8.2（边界零测开集的 Dirichlet Weyl 律）。** 设 $\Omega\subset\mathbb R^d$ 非空、有界且开，且 $d$ 维 Lebesgue 测度满足 $|\partial\Omega|=0$。则 Dirichlet Laplace 谱按重数计满足
$$
\lim_{\Lambda\to\infty}\frac{N_\Omega^{\mathrm D}(\Lambda)}{\Lambda^{d/2}}=c_d|\Omega|. \tag{8.2}
$$

**证明。** 给定网格边长 $a>0$，取所有互不相交的开立方体 $Q_{\mathbf k}=a(\mathbf k+(0,1)^d)$，$\mathbf k\in\mathbb Z^d$。记 $m_{\mathrm{in}}(a)$ 为闭包包含在 $\Omega$ 内的格子数，$m_{\mathrm{out}}(a)$ 为与 $\Omega$ 相交的格子数；两数都有限。对各内部格子在 $\Omega$ 内作零延拓，由式（7.4）得下界
$$
m_{\mathrm{in}}(a)N_{Q_a}^{\mathrm D}(\Lambda)\le N_\Omega^{\mathrm D}(\Lambda),
$$
其中 $Q_a=(0,a)^d$。

为了得到上界，先把 $u\in H^1_0(\Omega)$ 零延拓到 $\mathbb R^d$，再限制到所有外覆盖格子。这里的外覆盖格子包括完全在域内的格子。各个限制属于相应的 $H^1(Q_{\mathbf k})$，无需在立方体各面为零。网格面是零测集；在 $\Omega$ 外，零延拓及其弱梯度几乎处处为零，见命题 7.3。故这一映射保持质量与能量，并是线性单射。把式（7.2）用于相应的立方体 Neumann 直和，得
$$
N_\Omega^{\mathrm D}(\Lambda)\le m_{\mathrm{out}}(a)N_{Q_a}^{\mathrm N}(\Lambda). \tag{8.3}
$$
这里比较的是完整立方体，不必估计边界格子与 $\Omega$ 的交集上的 Neumann 谱。

固定 $a$，把两条界除以 $\Lambda^{d/2}$，再令 $\Lambda\to\infty$。由式（8.1），下极限至少为 $c_dm_{\mathrm{in}}(a)a^d$，上极限至多为 $c_dm_{\mathrm{out}}(a)a^d$。

最后令 $a\downarrow0$。除去零测的格子面，$\Omega$ 内到补集距离大于 $a\sqrt d$ 的点都落在内部格子里。所以 $m_{\mathrm{in}}(a)a^d\to|\Omega|$：这类核心区域随尺度趋零而增大到 $\Omega$，而内部格子的总量不超过 $|\Omega|$。另一方面，外覆盖格子的并覆盖 $\Omega$ 到一个零测集，并且包含在 $\{x:\operatorname{dist}(x,\Omega)<a\sqrt d\}$ 内。由测度的从上连续性，后者的体积趋于 $|\overline\Omega|=|\Omega|$，所以 $m_{\mathrm{out}}(a)a^d\to|\Omega|$。两个界因而逼到同一个数，给出式（8.2）。

这个证明中的边界假设用在外层格子的总体积上；并没有从边界零测推出 Neumann 紧嵌入，更没有为任意有界开集证明 Neumann Weyl 律。即使要求边界零测，Neumann 零特征值仍可能有无限重数：取例 6.2 的开集 $G$，再与 $(0,1)^{d-1}$ 作直积。边界含在可数个坐标超平面内，各条盒状分支上的常值示性函数给出彼此正交的零模态。

**推论 8.3（有限立方体分割的两种 Weyl 主项）。** 若 $\Omega$ 内有有限个两两不交的开立方体 $Q_1,\ldots,Q_m$，边长可以不同，且 $|\Omega\setminus\bigcup_j Q_j|=0$，则 Dirichlet 与 Neumann 的计数都满足式（8.2），Neumann 计数用 $N_\Omega^{\mathrm N}$ 代替。

**证明。** 每个立方体的 Neumann 紧嵌入成立。从定理 7.4 得到原区域的 Neumann 紧嵌入和两侧夹逼。固定这组立方体，由命题 8.1，夹逼式的左右两边除以 $\Lambda^{d/2}$ 后同趋于 $c_d\sum_j |Q_j|=c_d|\Omega|$，故中间两种计数具有相同主项。这一路不需要再把分割加密。

## 8.3 谱计数渐近到热迹渐近

**命题 8.4（计数渐近给出热迹渐近）。** 设一列按重数计的非负特征值具有有限计数 $N(\Lambda)$，且 $N(\Lambda)\sim C\Lambda^\alpha$（$\Lambda\to\infty$），其中 $C,\alpha>0$。则对每个 $t>0$，热迹有限，而且
$$
Z(t)=t\int_0^\infty e^{-t\Lambda}N(\Lambda)\,d\Lambda,
\qquad
\lim_{t\downarrow0}t^\alpha Z(t)=C\,\Gamma(1+\alpha),
$$
其中 $\Gamma(1+\alpha)=\int_0^\infty e^{-s}s^\alpha\,ds$。

**证明。** 每一项可写为 $e^{-t\lambda_j}=t\int_{\lambda_j}^\infty e^{-t\Lambda}\,d\Lambda$。被积函数非负，用 Tonelli 交换积分与求和，便得到计数公式；即使 $\lambda_j=0$ 也原样计入。由假设，存在 $M$ 使 $N(\Lambda)\le M(1+\Lambda^\alpha)$ 对所有 $\Lambda\ge0$ 成立，因而积分有限。换元 $s=t\Lambda$ 得
$$
t^\alpha Z(t)=\int_0^\infty e^{-s}t^\alpha N(s/t)\,ds.
$$
对每个 $s>0$，内部的 $t^\alpha N(s/t)$ 趋于 $Cs^\alpha$。取 $0<t\le1$ 时，其绝对值由 $M(1+s^\alpha)$ 控制，乘以 $e^{-s}$ 后可积。用控制收敛定理即得极限。

**推论 8.5（热迹的体积主项）。** 在定理 8.2 的 Dirichlet 情形，或者推论 8.3 的两种边界情形，
$$
Z_\Omega^B(t)\sim \frac{|\Omega|}{(4\pi t)^{d/2}}\qquad(t\downarrow0).
$$

**证明。** 代入 $C=c_d|\Omega|$ 与 $\alpha=d/2$。为化简常数，从另一方面计算 $\int_{\mathbb R^d}e^{-|x|^2}\,dx=\pi^{d/2}$：半径 $r$ 的球体积为 $\omega_d r^d$，按半径积分并分部积分，得到 $\int_{\mathbb R^d}e^{-|x|^2}\,dx=\omega_d\int_0^\infty 2r^{d+1}e^{-r^2}\,dr=\omega_d\Gamma(1+d/2)$。于是 $c_d\Gamma(1+d/2)=(4\pi)^{-d/2}$，所求公式成立。

**例题 8.6（不求圆盘的振型）。** 对半径 $R>0$ 的平面开圆盘 $\Omega$，求 Dirichlet 计数和热迹的主项。

**解。** 圆周包含在半径 $R-\varepsilon$ 与 $R+\varepsilon$ 之间的环带内，环带面积随 $\varepsilon\downarrow0$ 而趋于零，所以边界满足定理 8.2 的假设。平面中 $c_2=1/(4\pi)$，而 $|\Omega|=\pi R^2$，因此
$$
N_\Omega^{\mathrm D}(\Lambda)\sim(R^2/4)\Lambda,
\qquad
Z_\Omega^{\mathrm D}(t)\sim\frac{R^2}{4t}.
$$
这里没有求出任何一个圆盘特征值。体积主项只描述高频计数和短时热迹的首项，不表示同面积开集的频谱相同，也不表示边界项已经求出。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1**　对三维单位立方体，按恰有几个正坐标把 $N^{\mathrm N}(\Lambda)-N^{\mathrm D}(\Lambda)$ 写成二维与一维计数的和。用第五章的平面正方形计数，求这一差值的 $\Lambda$ 主项与 $O(\sqrt\Lambda)$ 余项，并据此求热迹差的短时主项与 $O(t^{-1/2})$ 余项。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2**　沿用定理 8.2，另外设存在 $C_0,\delta_0>0$，使 $\{x:\operatorname{dist}(x,\partial\Omega)<\delta\}$ 的体积至多为 $C_0\delta$，其中 $0<\delta<\delta_0$。用网格夹逼证明
$$
N_\Omega^{\mathrm D}(\Lambda)
=c_d|\Omega|\Lambda^{d/2}+O(\Lambda^{d/2-1/4}).
$$
提示：先保留网格边长 $a$ 和 $\Lambda$ 两项误差，再令 $a$ 随 $\Lambda$ 缩小。此结论不是一般的最佳余项断言。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3**　取两个等面积矩形 $Q=(0,1)^2$ 与 $R=(0,2)\times(0,1/2)$。用命题 5.7 求 $Z_R^B(t)/Z_Q^B(t)$ 的极限，并求 $\sqrt t\,[Z_R^B(t)-Z_Q^B(t)]$ 的极限，分别取 $B=\mathrm D$ 和 $B=\mathrm N$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4**　考虑 L 形开集
$$
\Omega=\{(x,y)\in(0,2)^2:x<1\text{ 或 }y<1\}.
$$
用三个开单位正方形夹逼。在 $\Lambda=2\pi^2$ 处为两种边界条件的计数分别给出共同的数值上下界；再求两种计数和两种热迹的主项。利用 $Omega\subseteq(0,2)^2$ 的 Dirichlet 单调性，再缩紧有限阈值处 Dirichlet 计数的上界。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5**　假设某谱表的计数满足 $N(\Lambda)\sim C\Lambda^\alpha$，其中 $C,\alpha>0$。即使存在重特征值，证明其第 $j$ 项仍满足 $\lambda_j\sim(j/C)^{1/\alpha}$。将这一结论用于定理 8.2，写出第 $j$ 个 Dirichlet 特征值的主项。

</div>
