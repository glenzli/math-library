# 第二十八章　Stieltjes 变换的虚部，怎样还原真实轴上的质量

之前的 Laplace、Fourier 和 Mellin 反演主要恢复函数信息；在积分方程与谱理论中，待恢复对象还经常是概率测度、带有原子的分布，甚至没有普通密度的奇异测度。对实轴上的有限非负测度，Stieltjes 变换将它变为非实点上的全纯函数，其上半平面虚部恰是经过 Poisson 核平滑的测度密度。本章以此证明区间质量反演及原子判据，再用一个明确误差估计区分有限高度的平滑值与真实边界测度，为下一章使用离散矩数据恢复测度建立连续变换背景。

## 28.1 符号约定、全纯性与正性

设 $\mu$ 为 $\mathbb R$ 上有限非负 Borel 测度，定义
$$
 S_\mu(z)=\int_\mathbb R\frac1{s-z}\,d\mu(s),\qquad z\in\mathbb C\setminus\mathbb R.
$$
有些教材取相反符号 $1/(z-s)$；本章选上半平面虚部为正的约定。因为 $|s-z|\ge|\operatorname{Im}z|$，积分绝对收敛。在非实点的紧邻域上，任意固定阶的导数被 $k!/\operatorname{dist}(z,\mathbb R)^{k+1}$ 控制，所以由支配收敛得到 $S_\mu$ 全纯，且
$$
 S_\mu^{(k)}(z)=k!\int(s-z)^{-k-1}\,d\mu(s).
$$

**命题 28.1（Poisson 平滑）。** 对 $x\in\mathbb R,\eta>0$，
$$
 \frac1\pi\operatorname{Im}S_\mu(x+i\eta)
 =\int_\mathbb R P_\eta(x-s)\,d\mu(s),\qquad
 P_\eta(t)=\frac1\pi\frac{\eta}{t^2+\eta^2}.
 \tag{28.1}
$$
右侧记为 $u_\eta(x)\ge0$，且 $\int_{\mathbb R}u_\eta(x)\,dx=\mu(\mathbb R)$。

**证明。** 分母乘以共轭，$1/(s-x-i\eta)=(s-x+i\eta)/((s-x)^2+\eta^2)$，取虚部即得公式。Poisson 核非负且 $\int P_\eta=1$，后者由换元 $t=\eta v$ 后积分 $(1+v^2)^{-1}/\pi$ 得出。再用 Tonelli 换序即得总质量守恒。证毕。

因此在固定高度 $\eta$ 观测到的是绝对连续密度 $u_\eta$，无论原始测度是否有密度。随着 $\eta$ 变小，这些密度可能在原子附近不断增高，而非趋向一个处处有限的普通函数。

## 28.2 区间反演与原子单独恢复

**定理 28.2（Stieltjes 区间反演）。** 若 $a<b$，则
$$
 \lim_{\eta\downarrow0}\frac1\pi\int_a^b
       \operatorname{Im}S_\mu(x+i\eta)\,dx
 =\mu((a,b))+\frac12\mu(\{a\})+\frac12\mu(\{b\}). \tag{28.2}
$$
每个单点的质量又由
$$
 \mu(\{a\})=\lim_{\eta\downarrow0}
     \eta\,\operatorname{Im}S_\mu(a+i\eta)
 \tag{28.3}
$$
独立恢复。

**证明。** 用 (28.1) 交换积分，
$$
 \int_a^b u_\eta(x)\,dx
 =\int_\mathbb R\frac1\pi
 \left[\arctan\frac{b-s}{\eta}-\arctan\frac{a-s}{\eta}\right]d\mu(s).
$$
方括号除以 $\pi$ 的值始终在零与一之间。若 $a<s<b$，两反正切分别趋于 $\pi/2,-\pi/2$，故极限为一；若 $s$ 在区间闭包之外，二者趋向同一端，极限为零；若 $s=a$ 或 $s=b$，极限为 $1/2$。因为测度有限，支配收敛直接给 (28.2)。同理，
$$
 \eta\,\operatorname{Im}S_\mu(a+i\eta)
 =\int_\mathbb R\frac{\eta^2}{(s-a)^2+\eta^2}\,d\mu(s).
$$
被积函数在 $s=a$ 恒为一，其他点趋零，且被一控制，故极限为单点质量。证毕。

**推论 28.3（变换唯一决定测度）。** 若两个有限非负测度的 Stieltjes 变换在上半平面相同，则两个测度相同。

**证明。** (28.3) 先给两测度全部原子质量相同，再由 (28.2) 给每个有限开区间的质量相同。这些区间生成实轴 Borel 集，并由有限性和单调收敛可扩展至半开区间及全轴；有限测度的唯一性定理给结论。实际上若两个全纯变换仅在上半平面的一个具有域内聚点的无限集合相同，恒等定理也会使它们处处相同。证毕。

## 28.3 有限高度的弱反演误差

区间反演给出极限，但不一定告诉我们有限 $\eta$ 时观测精度如何。对连续测试函数，可以利用 Poisson 核尾部的显式积分给出明确界。

**定理 28.4（弱反演及 Lipschitz 测试界）。** 对任意有界连续函数 $\varphi:\mathbb R\to\mathbb R$，
$$
 \int_\mathbb R\varphi(x)u_\eta(x)\,dx
 \longrightarrow\int_\mathbb R\varphi(s)\,d\mu(s).
 \tag{28.4}
$$
若 $\|\varphi\|_\infty\le B$ 且其 Lipschitz 常数至多 $L$，则对任意 $\delta>0$，
$$
 \left|\int\varphi u_\eta-\int\varphi\,d\mu\right|
 \le\mu(\mathbb R)\left[
 \frac{L\eta}{\pi}\log(1+\delta^2/\eta^2)+
 \frac{4B\eta}{\pi\delta}\right]. \tag{28.5}
$$

**证明。** 由有界测试及总质量守恒，Fubini 合法，故差值等于
$$
 \int_\mathbb R\int_\mathbb R
  [\varphi(s+t)-\varphi(s)]P_\eta(t)\,dt\,d\mu(s).
$$
对固定 $s$，$\varphi$ 在 $s$ 连续，因此可将内层积分分成 $|t|\le\delta$ 与外部：先选小 $\delta$ 控制内部连续性误差，外部由 $2B\int_{|t|>\delta}P_\eta(t)\,dt\to0$ 控制。内层差值始终不超过 $2B$，对有限测度再用支配收敛得 (28.4)。

在 Lipschitz 情形，内段误差不超过 $L|t|$。直接积分得
$$
 \int_{|t|\le\delta}|t|P_\eta(t)\,dt
 =\frac{\eta}{\pi}\log(1+\delta^2/\eta^2).
$$
尾部利用 $P_\eta(t)\le\eta/(\pi t^2)$，故 $\int_{|t|>\delta}P_\eta\le2\eta/(\pi\delta)$，乘 $2B$ 并积分总质量给 (28.5)。证毕。

例如固定 $\delta=1$，当 $\eta\downarrow0$ 时右端为 $O(\eta\log(1/\eta))$，常数依赖测试函数的有界性、Lipschitz 性和总质量。不能简单使用整个 Poisson 核的一阶绝对矩，因为 $\int |t|P_\eta(t)\,dt=\infty$；正是对数项体现了长尾的代价。

**推论 28.5（连续密度的边界读出）。** 若在 $x_0$ 的某个开邻域内 $\mu$ 具有在 $x_0$ 连续的密度 $f$，则 $u_\eta(x_0)\to f(x_0)$。

**证明。** 将积分按 $|s-x_0|<\delta$ 与外部分开，选择 $\delta$ 足够小使局部密度存在且 $|f(s)-f(x_0)|$ 小于任给的 $\varepsilon$（几乎处处）。内层常数项趋于 $f(x_0)$，误差至多 $\varepsilon$；外层测度项至多 $\eta\mu(\mathbb R)/(\pi\delta^2)\to0$。令 $\varepsilon\downarrow0$ 即得。证毕。

## 28.4 紧支撑测度的矩与远场展开

如果测度支撑于 $[-R,R]$，则对 $|z|>R$（不在支撑上即可定义积分），
$$
 \frac1{s-z}=-\sum_{k=0}^\infty\frac{s^k}{z^{k+1}}.
$$
该级数关于支撑一致绝对收敛，所以
$$
 S_\mu(z)=-\sum_{k=0}^\infty\frac{m_k}{z^{k+1}},\qquad
 m_k=\int s^k\,d\mu(s).
$$
由此，远离测度的展开系数读取了各阶矩；若只知道有限个这样的矩，能否判断它们来自某个非负测度？下一章将在支撑为 $[0,1]$ 时对无限矩列给出精确判据，并构造仅使用有限阶矩的离散近似。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1** 对 $\mu=2\delta_{-1}+3\delta_2$，写出 Stieltjes 变换，求 (28.2) 在区间 $[-1,2]$ 内的极限，并独立用 (28.3) 求 $-1$ 处的原子质量。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2** 对 $d\mu(s)=1_{[0,1]}(s)\,ds$，直接积分求 $u_\eta(x)$，并说明在 $x=0,1/2,1$ 处各自的极限。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3** 设 $\mu(\mathbb R)=2$，测试函数 $\|\varphi\|_\infty\le1$ 且 Lipschitz 常数至多三。取 $\eta=1/100,\delta=1$，利用 (28.5) 给明确误差上界。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4** 证明对于任意有限非负测度，$\lim_{y\to\infty}y\operatorname{Im}S_\mu(iy)=\mu(\mathbb R)$。该极限是否需要有限二阶矩假设？

</div>

<div data-mb-exercise="ch28-ex05">

**28.5** 设 $\mu$ 支撑于 $[0,1]$，且 $m_0=1,m_1=2/3,m_2=1/2$。写出 $S_\mu(z)$ 在无穷远的前三项及明确的余项范数上界（对 $|z|>1$）。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
