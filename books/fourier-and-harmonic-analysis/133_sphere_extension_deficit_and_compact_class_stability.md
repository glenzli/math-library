# 第一百三十三章 球面延拓亏损的分层证书与紧正则类上的全局稳定性

球面四次延拓的锐常数及完整复极值族现在都已确定。本章研究亏损究竟能控制什么：先保留条件圆内相位方差、反极点模差以及低角频平方模的三个非负账本，再在明确的正则性假设下给出较强的定量模控制。最后结合局部谱隙和紧性，证明每个固定正阶 Sobolev 有界类上的全局平方稳定性。我们将区分这个结论与尚未从本书前述方法证明的无附加正则性全局稳定性。

## 133.1 亏损分层及条件圆相位方差

沿用第129章的规范。对 $f\in L^2(S^2)$，定义 $F=|f|$、$g=\sqrt{(F^2+F(-\cdot)^2)/2}$、$M=\|f\|_2^2$、$q=g^2$。第128–129章给四项非负分解

$$
\begin{aligned}
\mathfrak D(f)
={}&[J(F)-J(f)]+[J(g)-J(F)]\\
&+\left[\tfrac{3\pi}{2}\mathcal E(q\sigma)-J(g)\right]
+\left[2\pi M^2-\tfrac{3\pi}{2}\mathcal E(q\sigma)\right],
\end{aligned}
$$

其中 $\mathcal E(q\sigma)=\iint|\omega-\eta|q(\omega)q(\eta)d\sigma(\omega)d\sigma(\eta)$。这不是仅有上界的形式，而是四个分别非负的量精确相加。

第一个量可直接研究条件圆的复相位。对有界 $f$，记 $H(\omega,\eta)=f(\omega)f(\eta)$，$b(s)=\int H\,dP_s$、$d(s)=\int |H|dP_s$，则

$$
J(F)-J(f)=\int C(s)^2[d(s)^2-|b(s)|^2]\,d^3s.
$$

在每个条件圆，取两组独立的有序点对，分别记乘积为 $H,H'$。精确地

$$
d(s)^2-|b(s)|^2=\tfrac12\int\!\!\int
2(|H||H'|-\operatorname{Re}(H\overline{H'}))\,dP_s dP_s .
$$

被积量非负。如果写 $H=|H|Z$，当 $H=0$ 时任选 $|Z|=1$，则 $2(|H||H'|-\operatorname{Re}(H\overline{H'}))=|H||H'||Z-Z'|^2$。这就是相位不一致的加权方差账本。

特别若 $|f|=1$，$d(s)=1$，且 $\int |H-b(s)|^2dP_s=1-|b(s)|^2$。于是

$$
\mathfrak D(f)=\int C(s)^2\int |H-b(s)|^2dP_s\,d^3s.
$$

因为 $C(s)\ge\pi$ 在 $0<|s|<2$ 上成立，再用两点和的分解，

$$
\boxed{\int_{S^2\times S^2}
|f(\omega)f(\eta)-b(\omega+\eta)|^2\,d\sigma(\omega)d\sigma(\eta)
\le \mathfrak D(f)/\pi.}
$$

该估计明确指出接近极值时，两点乘积在均方意义几乎只依赖和；第132章用恰好零误差的版本证明了相位分类。然而不能仅把零误差分类机械推广为任意近解的定量距离估计，后面仍需要额外紧性。

## 133.2 反极点模差的非退化定量账本

设有界非负 $F$ 并进一步假设反极点均方根 $g$ 满足 $0<a\le g\le b<\infty$ 几乎处处。我们加强第128章的六项平均不等式。对四个相应点取 $a_i=F(\omega_i)$、$b_i=F(-\omega_i)$，将每一对归一使 $a_i^2+b_i^2=1$（本节推导中暂保持同一字母表示归一值）。设 $\epsilon_i=(a_i-b_i)^2=1-2a_ib_i\in[0,1]$。六项和由 Cauchy–Schwarz 控制为两个向量范数的乘积，第一范数平方为

$$
1+2a_1b_1a_2b_2
=\tfrac32-\tfrac12(\epsilon_1+\epsilon_2-\epsilon_1\epsilon_2)
\le \tfrac32-\tfrac14(\epsilon_1+\epsilon_2),
$$

因为 $\epsilon_1\epsilon_2\le(\epsilon_1+\epsilon_2)/2$；第二范数同样。再由几何平均不超过算术平均，六项和不超过 $3/2-\sum_i\epsilon_i/8$。除以六、恢复每对原尺度（其乘积为 $4\prod_i g(\omega_i)$），得到逐点估计

$$
\prod_i g(\omega_i)
-\frac16\sum_{|S|=2}\prod_{i\in S}F(\omega_i)\prod_{i\notin S}F(-\omega_i)
\ge\frac1{12}\prod_i g(\omega_i)\sum_i\epsilon_i,
$$

其中此时 $\epsilon_i=(F(\omega_i)-F(-\omega_i))^2/(2g(\omega_i)^2)$。在四点碰撞测度 $\mathscr C$ 上积分，并用其每个单坐标边缘为 $8\pi^2\sigma$（第128章），以及 $a\le g\le b$，便有

$$
\boxed{J(g)-J(F)\ge
\frac{4\pi^2a^4}{3b^2}\|F-F(-\cdot)\|_2^2.}
$$

具体地，先把 $\prod_i g_i$ 用 $a^4$ 下界，再把四个 $\epsilon_i$ 的积分写成四次边缘积分，最后每个 $\epsilon_i$ 用模差平方除以 $2b^2$ 下界。所有零测条件可借单坐标边缘传递到碰撞测度上。

这显示反极点平均后的质量信息虽会丢掉模差的奇部分，但第一步对称化本身也包含一项控制该部分的亏损。这里 $a>0$ 与 $b<\infty$ 是定量非退化条件，不能在未证明相应界的情况下将常数直接用于一般 $L^2$ 输入。

## 133.3 利用正阶正则性强化平均平方模估计

设 $f\in L^4(S^2)$、$M>0$，使 $q=g^2\in L^2$。记 $q_l$ 为 $l$ 阶球谐投影，定义谱 Sobolev 范数

$$
\|u\|_{H^s}^2=\sum_{l\ge0}(1+l(l+1))^s\|u_l\|_2^2 .
$$

设 $q_0=M/(4\pi)$ 既表示常数函数也表示零阶投影。第130章给

$$
\mathfrak D(f)\ge24\pi^2\sum_{l\ge1}
\frac{\|q_l\|_2^2}{(2l-1)(2l+1)(2l+3)}
$$

（奇数项因 $q$ 偶而为零）。分母与 $(1+l(l+1))^{3/2}$ 双侧同阶，例如使用 $2l-1\le2l+3\le5l$、$l\ge1$，故存在绝对常数 $C_0$ 使 $\|q-q_0\|_{H^{-3/2}}\le C_0\mathfrak D(f)^{1/2}$。

进一步设 $s>0$、$\|q-q_0\|_{H^s}\le B$。置 $\alpha=2s/(2s+3)\in(0,1)$，则 $(-3/2)\alpha+s(1-\alpha)=0$。在球谐平方系数和上用 Hölder，

$$
\|q-q_0\|_2\le
\|q-q_0\|_{H^{-3/2}}^\alpha
\|q-q_0\|_{H^s}^{1-\alpha}
\le C_0^\alpha B^{3/(2s+3)}\mathfrak D(f)^{s/(2s+3)}.
$$

再假设第2节的非退化界 $a\le g\le b$ 成立。对任一点，逆三角不等式给

$$
|F-g|\le\frac{|F-F(-\cdot)|}{\sqrt2}.
$$

而因为 $g=\sqrt q$、$q_0>0$，有 $|g-\sqrt{q_0}|=|q-q_0|/(\sqrt q+\sqrt{q_0})\le |q-q_0|/\sqrt{q_0}$。结合第2节的界与总亏损支配每个非负量，得到显式模控制：

$$
\|F-\sqrt{q_0}\|_2
\le \frac{\sqrt3\,b}{2\sqrt2\,\pi a^2}\mathfrak D(f)^{1/2}
+\frac{C_0^\alpha}{\sqrt{q_0}} B^{3/(2s+3)}
\mathfrak D(f)^{s/(2s+3)}.
$$

这个结论特别适用于一批具有统一正阶平方模控制、又没有反极点同时衰竭的输入。它体现两个机制：对称化亏损控制反极点模差，距离核亏损与正阶正则性共同控制均方根与常数之间的差。与相位无关的结论不能替代复极值族距离的控制。

## 133.4 完整延拓泛函的紧正则类稳定性

记 $\mathcal M=\{c e^{ip\cdot\omega}:c\in\mathbb C,p\in\mathbb R^3\}$（含零）。固定 $s>0$ 与 $B>0$，考虑归一类

$$
K_{s,B}=\{f\in H^s(S^2;\mathbb C):\|f\|_2=1,\ \|f\|_{H^s}\le B\}.
$$

若该类非空，它在 $L^2$ 中紧。证明：对第 $l>N$ 的球谐尾部，平方范数至多 $B^2(1+(N+1)(N+2))^{-s}$，一致趋于零。低阶模式构成有限维空间且投影有界，故可对任意序列取逐个低阶投影收敛的对角子列，再用一致尾界得到 $L^2$ Cauchy 性。极限的单位范数由强收敛保持，正阶上界则由每个有限部分球谐和的收敛及单调上确界得到，故极限仍属该类。

由于锐延拓不等式保证 $E:L^2\to L^4$ 有界，$\mathfrak D(f)$ 在 $L^2$ 中连续。如果 $f_j\in K_{s,B}$ 且 $\mathfrak D(f_j)\to0$，任一收敛子列的极限 $f_\infty$ 满足 $\|f_\infty\|_2=1$、$\mathfrak D(f_\infty)=0$。第132章完整分类给 $f_\infty\in\mathcal M$，所以沿该子列距离 $\operatorname{dist}(f_j,\mathcal M)\to0$。如果全序列距离不趋零，便有正下界子列，再取强收敛子列产生矛盾。换言之，在固定紧类内，小亏损强迫靠近极值族。

现在利用第131章局部定量稳定性：存在 $\delta_*,c_*>0$ 使当 $\|f-ce^{ip\cdot\omega}\|_2\le\delta_*|c|$ 且 $c\ne0$ 时，

$$
\mathfrak D(f)\ge c_*|c|^2\operatorname{dist}(f,\mathcal M)^2 .
$$

对单位范数的 $f$，若 $d_f=\operatorname{dist}(f,\mathcal M)<\epsilon$，可选 $ce^{ip\cdot\omega}$ 距离小于 $2\epsilon$，由反三角不等式得 $|c|\sqrt{4\pi}>1-2\epsilon$。选择 $\epsilon\le1/4$ 且 $2\epsilon<\delta_*/(2\sqrt{4\pi})$，便可应用局部界并得 $\mathfrak D(f)\ge c_*/(16\pi)d_f^2$。

对 $K_{s,B}$ 中 $d_f\ge\epsilon$ 的部分，距离函数无论 $\mathcal M$ 是否闭都为 1-Lipschitz，故该部分紧；若非空，其连续亏损函数有严格正最小值 $\kappa$，否则最小点将是完整极值族的一员而与 $d_f\ge\epsilon$ 矛盾。因 $0\in\mathcal M$，$d_f\le\|f\|_2=1$，所以在这部分有 $\mathfrak D(f)\ge\kappa d_f^2$。两部分合并得到

$$
\boxed{\mathfrak D(f)\ge c_{s,B}\operatorname{dist}(f,\mathcal M)^2
\quad\text{对所有 }f\in K_{s,B},\qquad c_{s,B}>0.}
$$

常数通过紧性论证存在，没有显式依赖式。若 $f\ne0$ 且 $\|f\|_{H^s}\le B\|f\|_2$，归一化后再用四次齐次性及 $\mathcal M$ 对标量乘法封闭，可得 $\mathfrak D(f)\ge c_{s,B}\|f\|_2^2\operatorname{dist}(f,\mathcal M)^2$。这也适用于已找到相位平移使归一化后 Sobolev 范数不超过 $B$ 的输入，因为 $\mathfrak D$ 与该距离均对线性相位不变。

## 133.5 不能从紧类结论自动推出无条件全局稳定性

上述证明的紧性使用正阶 Sobolev 范数的固定相对上界，单纯 $\|f\|_2=1$ 无法保证此界。例如 $f_p=e^{ip\cdot\omega}/\sqrt{4\pi}$ 亏损恒为零，但随着 $|p|\to\infty$，其正阶 Sobolev 范数无界。确实，对任何固定球谐 $Y$，$\int e^{ip\cdot\omega}\overline{Y(\omega)}d\sigma\to0$ 当 $|p|\to\infty$：可先沿 $p$ 的方向旋转，在球面纬度变量上积分，或使用第120–121章的球面驻相展开；例如对固定有限球谐空间，可将方向旋转移到有限个基函数上，并对每个积分用一维 Riemann–Lebesgue 引理。这样 $f_p$ 弱趋零，而其 $L^2$ 范数恒为一；若存在正阶有界子列，第4节紧性会给强极限，矛盾。

极值族本身已包含这些逃逸相位，因此它们不是无条件稳定性的反例；它们展示了直接紧性论证为何需要先消去相位。要获得所有归一 $L^2$ 输入的统一全局平方稳定性，还需证明任意近极值序列允许的相位平移后具有足够的强紧性，或其他统一距离控制。第1节的相位方差、模亏损与完整等号分类都不应单独被宣称已经解决这一步。

## 习题

<div data-mb-exercise="ch133-ex01">

证明四项非负亏损分解及条件圆加权相位方差式，并导出单位模输入的均方加法函数方程误差界。

</div>

<div data-mb-exercise="ch133-ex02">

推导六项平均的定量反极点模差及 $J(g)-J(F)$ 的显式估计，验证常数和非退化假设。

</div>

<div data-mb-exercise="ch133-ex03">

证明球谐负阶与正阶的插值上界，结合反极点模差证明第3节的模控制。

</div>

<div data-mb-exercise="ch133-ex04">

完整证明固定正阶 Sobolev 有界归一类在 $L^2$ 中紧，以及该类的全局平方稳定性。

</div>

<div data-mb-exercise="ch133-ex05">

证明标量和相位调参下的推广，并解释相位逃逸为什么不构成全局稳定性反例。对有限球谐空间给出相位弱趋零的具体证明。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十三章)
