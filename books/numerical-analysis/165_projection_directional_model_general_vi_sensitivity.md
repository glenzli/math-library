# 第一百六十五章 用投影的方向模型计算非多面体平衡响应

对于多面体，临界锥上的变分不等式能够给出最优点的方向灵敏度。但半正定锥的例子已经表明：曲面上的切锥和法向量不完全决定原投影的一阶响应，忘记曲率会算错非对角耦合。一个更直接的办法，是把真正的投影方向导数放入法映射方程。它未必是线性算子、也未必是某个锥的欧氏投影，却继承了足够强的距离结构，可以解出唯一的平衡响应。

## 165.1 方向导数继承了投影的内积结构

设 $V$ 是非零有限维实内积空间，$C\subseteq V$ 为非空闭凸集，$P=P_C$。固定 $z_0\in V$、$x_0=P(z_0)$。假设投影在该点具有所有方向的 Hadamard 正方向导数，即对每个 $h\in V$，极限

$$
T(h)=\lim_{s\downarrow0,\ h_s\to h}\frac{P(z_0+sh_s)-x_0}s
$$

存在。二阶锥和半正定锥分别由第161、164章验证了这一假设。$T(0)=0$；对于 $\alpha>0$，将 $s$ 换成 $\alpha s$ 得 $T(\alpha h)=\alpha T(h)$，零尺度也成立。

对于任意两个方向 $h,k$，原投影的法向量条件给

$$
\langle P(z_0+sh)-P(z_0+sk),\, s(h-k)-P(z_0+sh)+P(z_0+sk)\rangle\ge0.
$$

除以 $s^2$ 并取极限得

$$
\langle T(h)-T(k),\,(h-k)-(T(h)-T(k))\rangle\ge0 .
$$

尤其将 $h-k$ 按这两项分解并展开范数平方，可知 $T$ 与 $I-T$ 均 $1$-Lipschitz。这个结构允许使用向量场的强单调性，即使 $T$ 不是某闭凸集的投影。

## 165.2 响应方程的唯一性和存在性

设 $F:V\to V$ 全局 $m$-强单调、$L$-Lipschitz、$0<m\le L$，在参考解 $x_0$ 可微，记线性导数为 $A$，从原不等式取差商可得 $\langle Av,v\rangle\ge m\|v\|^2$、$\|A\|\le L$。固定尺度 $a>0$、参考参数 $\beta_0$，假定 $x_0$ 是 $F(x)-\beta_0$ 在 $C$ 上的 VI 解，并将参考方程点取为 $z_0=x_0-a(F(x_0)-\beta_0)$；故 $x_0=P(z_0)$。定义局部方向方程

$$
\Gamma(h)=h-T(h)+aAT(h).
$$

沿用第147章的 $q_a=\sqrt{1-2am+a^2L^2}$、$K_a=1+q_a/(am)$。对 $h,k$ 令 $p=T(h)-T(k)$、$n=(h-k)-p$，则 $\langle p,n\rangle\ge0$，所以

$$
am\|p\|^2\le\langle p,\Gamma(h)-\Gamma(k)\rangle.
$$

由 Cauchy–Schwarz（若 $p=0$ 直接成立）得到 $\|p\|\le\|\Gamma(h)-\Gamma(k)\|/(am)$。同时 $h-k=\Gamma(h)-\Gamma(k)+(I-aA)p$、$\|I-aA\|\le q_a$，故 $\|h-k\|\le K_a\|\Gamma(h)-\Gamma(k)\|$。这已经给出一阶响应方程的单射性；存在性可以从原问题的可解性取得，而不需要假装 $T$ 的像是某个切锥。

**定理（Hadamard 参数响应）。** 定义 $\Phi_a(z)=aF(P(z))+z-P(z)$，记 $z(\beta)=\Phi_a^{-1}(a\beta)$、$x(\beta)=P(z(\beta))$，这些点由第147章的强单调 VI 定理唯一确定。对每个 $d\in V$，方程 $\Gamma(h)=ad$ 有唯一解 $h(d)$，并且

$$
\lim_{s\downarrow0,\ d_s\to d}\frac{z(\beta_0+sd_s)-z_0}{s}=h(d),\qquad
\lim_{s\downarrow0,\ d_s\to d}\frac{x(\beta_0+sd_s)-x_0}{s}=T(h(d)).
$$

**证明。** 令 $h_s=(z(\beta_0+sd_s)-z_0)/s$。原法映射的全局逆界给 $\|h_s\|\le aK_a\|d_s\|$，故这些差商有界。沿任意趋0的序列，取聚点 $h$ 的收敛子列。在该子列上，投影的 Hadamard 方向假设给原变量差商趋于 $T(h)$。因为 $F$ 在 $x_0$ 可微，用其线性展开代入 $\Phi_a(z(\beta_0+sd_s))-\Phi_a(z_0)=as d_s$，除以 $s$ 取极限，得到

$$
a d=h+(aA-I)T(h)=\Gamma(h).
$$

每个 $d$ 可用常方向序列构造此聚点，因此方向方程有解；已证明的逆界给唯一性。任意趋0序列的差商有界且只能有这个聚点，所以全族趋于 $h(d)$。再用投影的 Hadamard 方向导数得到第二个极限。证毕。

若 $0<a<2m/L^2$，则 $h=ad+(I-aA)T(h)$ 也是一个全空间收缩迭代，因为 $T$ 非扩张，右边的 Lipschitz 常数至多 $q_a<1$。这个求解不要求 $T$ 由线性矩阵表示。

## 165.3 二阶方向预报的实际误差

再假设投影在 $z_0$ 满足统一一阶预报余量 $\|P(z_0+h)-x_0-T(h)\|\le C_P\|h\|^2$ 对足够小的 $h$，且 $F$ 在 $x_0$ 的一个邻域可微、导数为 $H_F$-Lipschitz，其中 $C_P,H_F\ge0$。第164章的矩阵正部方向展开具有这一形式（把非零 $h$ 写为尺度 $\|h\|$ 与单位方向的乘积）。由沿线段积分的 Taylor 余项与投影非扩张性，

$$
\|\Phi_a(z_0+h)-\Phi_a(z_0)-\Gamma(h)\|
\le C_\Phi\|h\|^2,\qquad
C_\Phi=\|aA-I\|C_P+aH_F/2 .
$$

具体说，投影余项乘 $(aA-I)$，向量场的余项至多 $H_F\|P(z_0+h)-x_0\|^2/2$。两项相加就是这个估计。

取小的右端扰动 $d$，记 $\Delta z=z(\beta_0+d)-z_0$、$\widehat h=h(d)$。由原逆界 $\|\Delta z\|\le aK_a\|d\|$，由方向方程及上述余量 $\|\Gamma(\Delta z)-\Gamma(\widehat h)\|\le C_\Phi\|\Delta z\|^2$。应用 $\Gamma$ 的逆界，

$$
\|\Delta z-\widehat h\|\le K_a C_\Phi(aK_a)^2\|d\|^2 .
$$

再用投影的一阶预报、$T$ 的非扩张性，得到

$$
\|x(\beta_0+d)-x_0-T(\widehat h)\|
\le (C_P+K_a C_\Phi)(aK_a)^2\|d\|^2.
$$

这给出一个在右端所有足够小方向上有效的二阶误差认证，而不要求方向映射是线性的。

## 165.4 半正定约束的一项非对角响应

在 $V=\mathbb S^2$、$C=\mathbb S_+^2$ 上，令 $F(X)=2X+B$，$B=\operatorname{diag}(-4,1)$，$\beta_0=0,a=1$。则 $X_0=\operatorname{diag}(2,0)$ 满足互补条件，因为 $F(X_0)=\operatorname{diag}(0,1)$，故 $Z_0=X_0-F(X_0)=\operatorname{diag}(2,-1)$。按第164章，$T$ 在非对角方向 $H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 上是乘 $2/3$。这里 $A$ 是 $V$ 上乘2的线性算子，所以 $\Gamma=I+T$。取右端方向 $d=H$，唯一解为 $\widehat h=(3/5)H$；实际可行解的方向响应为 $T(\widehat h)=(2/5)H$。

原问题还可独立验证：$X(\beta)=P((\beta-B)/2)$，由投影最优条件直接检查该式和 VI 等价。在基点 $(\beta_0-B)/2=\operatorname{diag}(2,-1/2)$，投影方向系数为 $2/(2+1/2)=4/5$，而输入方向是 $H/2$，所以也得到 $2H/5$。如果原先只取临界锥投影，将非对角方向彻底保留，就会错误地预测 $H/2$。

## 习题

<div data-mb-exercise="ch165-ex01">

用第165.1节的内积估计证明 $T$ 与 $I-T$ 都非扩张，并证明 $\Gamma$ 的 Lipschitz 上界为 $1+aL$。不要求 $T$ 线性。

</div>

<div data-mb-exercise="ch165-ex02">

在 $C=[0,\infty)$、$F(x)=mx+\beta_0$、参考 $x_0=z_0=0$ 的一维模型中，求 $\Gamma(h)$ 的两个分支，解出方向 $h(d)$ 及 $T(h(d))$，核对真实 VI 的方向响应。

</div>

<div data-mb-exercise="ch165-ex03">

对第165.4节的矩阵模型，改取 $d=\operatorname{diag}(1,-2)$。求方程变量的方向 $h(d)$、可行变量的方向 $T(h(d))$，再用原变量投影公式直接复核。

</div>

<div data-mb-exercise="ch165-ex04">

设 $C$ 是任意非空闭凸锥，$F(x)=Ax+\beta_0$ 为强单调仿射场。证明在参考参数 $\beta_0$，方向方程对所有 $d$ 给出的预测实际上就是参数 $\beta_0+d$ 的精确解差，甚至无需小扰动假设。

</div>

<div data-mb-exercise="ch165-ex05">

在第165.3节的二阶余项假设下，若近似方向 $\widetilde h$ 只满足 $\|\Gamma(\widetilde h)-ad\|\le E$，证明原变量预测 $x_0+T(\widetilde h)$ 的误差至多 $(C_P+K_a C_\Phi)(aK_a)^2\|d\|^2+E/(am)$。写出保持二阶预测所需的 $E$ 阶数。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十五章)
