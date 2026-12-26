# 第一百零八章　KMS 条件为何是复时间的边界条件

矩阵 Gibbs 态的密度通常写成能量指数除以配分函数，但一般 C* 代数可能既没有适合取迹的表示，也没有属于代数的哈密顿量。热平衡的代数定义不能依赖这些额外结构。前章已经为任何点范数连续流构造了整解析元素；本章只用解析时间平移和态，定义 KMS 条件，再证明它等价于复平面条带上的边界交换。这个结果解释了为何热平衡远强于单纯的时间不变性，也给出一个只需在适当的稠密观测代数上检验的办法。最后在有限矩阵上重新推导 Gibbs 公式，以校验温度符号和态的唯一性。

## 108.1　解析恒等式与时间不变性

设 $A$ 为有幺 C* 代数，$(\alpha_t)_{t\in\mathbb R}$ 为点范数连续的星自同构流，$A_{\rm an}$ 是前章给出的稠密整解析星子代数。沿用第二十四章的约定，态 $\omega$ 称为逆温 $\beta\in\mathbb R$ 的 KMS 态，若

$$
\omega(ab)=\omega(b\alpha_{i\beta}(a))\qquad(a,b\in A_{\rm an}).
\tag{108.1}
$$

第一因子整解析时，第二因子可取任意 $b\in A$：取整解析元范数逼近 $b$，两端均连续。$\beta=0$ 时，两边仅交换因子，稠密性说明条件正好等价于 $\omega$ 是迹态。负 $\beta$ 可等价地改用反向流和正逆温 $-\beta$。

**命题 108.1（非零逆温迫使不变）。** 若 $\beta\ne0$、$\omega$ 满足 (108.1)，则 $\omega\circ\alpha_t=\omega$ 对每个 $t\in\mathbb R$ 成立，且对 $a\in A_{\rm an}$ 有 $\omega(\alpha_z(a))=\omega(a)$ 对所有复 $z$ 成立。

**证明。** 固定 $a\in A_{\rm an}$，令 $f(z)=\omega(\alpha_z(a))$。这是一整个函数。把 $\alpha_z(a)$ 和单位代入 (108.1)，并使用解析流的群律，得到 $f(z)=f(z+i\beta)$。又因

$$
|\omega(\alpha_{x+iy}(a))|\le\|\alpha_x(\alpha_{iy}(a))\|=\|\alpha_{iy}(a)\|,
$$

右侧随 $y$ 连续并在 $0$ 与 $\beta$ 之间有有限上界，所以复周期性使 $f$ 在全平面有界。Liouville 定理推出它为常数。因此在解析子代数上得不变性，再以范数稠密性推广到 $A$。证毕。

零逆温不应漏掉例外。在 $C(\mathbb T)$ 的圆周平移中，每个态都是迹（因为代数交换），但在单点取值的态不随任意平移保持不变；它是本定义的零逆温 KMS 态，却不是不变态。

## 108.2　从解析公式到闭条带

在本节固定 $\beta>0$，定义闭条带 $\mathcal S_\beta=\{z:0\le\operatorname{Im}z\le\beta\}$。

**定理 108.2（KMS 条带刻画）。** (108.1) 等价于：对每个 $a,b\in A$，存在有界连续函数 $F_{a,b}:\mathcal S_\beta\to\mathbb C$，其在条带内部全纯，且

$$
F_{a,b}(t)=\omega(a\alpha_t(b)),\qquad
F_{a,b}(t+i\beta)=\omega(\alpha_t(b)a)
\quad(t\in\mathbb R).
\tag{108.2}
$$

该函数唯一，并满足 $\sup_{z\in\mathcal S_\beta}|F_{a,b}(z)|\le\|a\|\|b\|$。

**证明。** 先设 (108.1) 成立，且 $b$ 整解析。定义 $F(z)=\omega(a\alpha_z(b))$。它全纯，且对条带中 $z=x+iy$，$|F(z)|\le\|a\|\|\alpha_{iy}(b)\|$，所以在条带有界。上边界由 (108.1) 用第一因子 $\alpha_t(b)$、第二因子 $a$ 得到，两条边界绝对值均不超过 $C=\|a\|\|b\|$。

这里说明无限条带的边界估计。若 $F$ 在条带有界，令 $F_\eta(z)=F(z)e^{-\eta z^2}$，其中 $\eta>0$。在两条水平边界上，模不超过 $C e^{\eta\beta^2}$；在竖直边 $x=\pm R$ 上，模不超过 $(\sup|F|)e^{-\eta R^2+\eta\beta^2}$，随 $R\to\infty$ 趋零。对有限矩形用最大模原理，令 $R\to\infty$，再令 $\eta\downarrow0$ 得 $|F(z)|\le C$。因此解析 $b$ 的情况下估计成立。

对一般 $b$，令 $b_n\in A_{\rm an}$ 且 $b_n\to b$。由于 $F_{a,b_n}-F_{a,b_m}=F_{a,b_n-b_m}$，新估计使其在整个闭条带上一致 Cauchy。连续函数的一致极限连续且有界，在开条带的紧集上一致收敛保证全纯性；边界取极限得到 (108.2)。

反向，若有 (108.2)，固定解析 $b$。函数 $\omega(a\alpha_z(b))$ 和 $F_{a,b}$ 都在条带内解析且在实轴边界上连续相等。它们的差在实边界为零，由 Schwarz 反射原理（实边界值为零）局部延拓过实轴，再用解析函数唯一性知差在条带内为零。这一论证也给出 (108.2) 解的唯一性。取 $t=0$ 的上边界，得 $\omega(a\alpha_{i\beta}(b))=\omega(ba)$，恰是 (108.1) 的换名形式。证毕。

上边界不是对下边界随意延拓得到另一个值；两者由同一个有界全纯函数连接，并且上边界的观测量次序被反转。这是热平衡条件可直接在相关函数中体现的内容。

## 108.3　稠密不变观测代数上的检验

前面计算词代数或图代数时，可用周期流的 Fourier 方法把有限词的条件推广。一般流没有共同周期，但高斯积分仍提供相同的推广机制。

**命题 108.3（稠密解析代数检验）。** 设 $D\subset A_{\rm an}$ 是范数稠密的复线性空间，且 $\alpha_t(D)\subset D$ 对每个 $t\in\mathbb R$ 成立。若 (108.1) 对所有 $a,b\in D$ 成立，则对全体整解析元成立。

**证明。** 第一因子 $d\in D$ 固定后，第二因子可由稠密性扩至任意 $b\in A$。再把第一因子代入 $\alpha_s(d)\in D$ 并以 $g_\varepsilon(s)$ 积分，得到

$$
\omega(d_\varepsilon b)=\omega\left(b\int g_\varepsilon(s)\alpha_s(\alpha_{i\beta}(d))\,ds\right)
=\omega(b\alpha_{i\beta}(d_\varepsilon)).
$$

最后一式来自整解析 $d$ 的轨道延拓：$z\mapsto\int g_\varepsilon(s)\alpha_s(\alpha_z(d))\,ds$ 整全纯，与实轨道相合。对紧复区域上的 $\alpha_z(d)$ 有范数上界，且积分算子有界，所以全纯性可直接由连续线性算子保持。

给定 $a\in A$，取 $d_n\to a$，固定 $\varepsilon$。高斯估计给

$$
\|(d_n)_\varepsilon-a_\varepsilon\|\le\|d_n-a\|,\qquad
\|\alpha_{i\beta}((d_n)_\varepsilon-a_\varepsilon)\|\le e^{\beta^2/\varepsilon^2}\|d_n-a\|.
$$

故该恒等式传到 $a_\varepsilon$。现在额外假定 $a$ 整解析。由同一延拓公式，$\alpha_{i\beta}(a_\varepsilon)=(\alpha_{i\beta}(a))_\varepsilon$。令 $\varepsilon\downarrow0$，两端所需的两种范数逼近都成立，结论得证。

由此还有一个简单的闭性事实：对固定流和固定逆温，KMS 态集合为状态空间的弱星闭凸子集。因为 (108.1) 对每组固定解析元只是关于态的两个固定元素取值之等式；所有这些等式的交仍是闭凸条件。在状态空间弱星紧的前提下，它自身也紧（但可能为空）。

## 108.4　有限矩阵上的唯一 Gibbs 态

**定理 108.4（矩阵 Gibbs 分类）。** 设 $A=M_n(\mathbb C)$，$\alpha_t(a)=e^{itH}ae^{-itH}$，其中 $H=H^*$。对任意实 $\beta$，唯一的 KMS 态为

$$
\omega_\beta(a)=\operatorname{Tr}(\rho_\beta a),\qquad
\rho_\beta=\frac{e^{-\beta H}}{\operatorname{Tr}(e^{-\beta H})}.
$$

此处的 $\operatorname{Tr}$ 是普通未归一化矩阵迹。

**证明。** 每个元素都整解析，$\alpha_{i\beta}(a)=e^{-\beta H}ae^{\beta H}$。设态密度为 $\rho$，则对所有 $a,b$，由有限矩阵迹的循环性，(108.1) 等价于

$$
\operatorname{Tr}\big((\rho a-\alpha_{i\beta}(a)\rho)b\big)=0.
$$

矩阵迹配对非退化（可逐个取矩阵单位），故 $\rho a=e^{-\beta H}ae^{\beta H}\rho$。左乘 $e^{\beta H}$ 后，$e^{\beta H}\rho$ 与所有矩阵对易，于是为标量矩阵。由 $\operatorname{Tr}\rho=1$ 得 $\rho=\rho_\beta$。反向，将此密度代入上式验证即可，其正性和单位迹来自自伴 $H$ 的谱分解。证毕。

在有限直和 $A=\bigoplus_{j=1}^k M_{n_j}(\mathbb C)$、各块由 $H_j=H_j^*$ 实现的流中，每个态有唯一非负中心权 $p_j$、$\sum p_j=1$，正权块上有归一化态。用各中心投影隔离 (108.1)，可知 KMS 态正是各块 Gibbs 态的凸组合，权可任意选择；权零块无需指定其态。因此全代数即便有限维，KMS 态也不一定唯一。矩阵因子的唯一性依赖其中心是标量，这不是解析条带本身保证的。

以 $H=\operatorname{diag}(0,1)$ 为例，所有对角密度都不变，但 KMS 要求激发与基态的权之比为 $e^{-\beta}$。若 $\beta>0$，高能级权必小于低能级权，这也检验了虚时间号法。

## 习题

[查看本章题解](SOLUTIONS.md#第一百零八章)

<div data-mb-exercise="ch108-ex01">

**练习 108.1（本征观测量与不变性）。** 设 $\alpha_t(a)=e^{it\lambda}a$，其中 $\lambda\in\mathbb R\setminus\{0\}$。证明任一非零实逆温的 KMS 态满足 $\omega(a)=0$；对零逆温给出不能推出这个结论的例子。

</div>

<div data-mb-exercise="ch108-ex02">

**练习 108.2（两个相关函数边界）。** 取 $H=\operatorname{diag}(0,2)$、$\beta=\log2$，令 $a=E_{12},b=E_{21}$。计算 $F_{a,b}(z)$ 及其上下边界，验证 (108.2)。

</div>

<div data-mb-exercise="ch108-ex03">

**练习 108.3（高斯之前的稠密验证）。** 在 $C(\mathbb T)$ 的平移中，判定 $\beta\ne0$ 时是否存在 KMS 态。先求唯一可能的不变态，再在三角多项式上检验 KMS 恒等式。

</div>

<div data-mb-exercise="ch108-ex04">

**练习 108.4（中心权自由）。** 取 $A=M_2(\mathbb C)\oplus\mathbb C$，第一块 $H=\operatorname{diag}(0,1)$，第二块流恒等，$\beta=\log3$。求所有 KMS 态，并列出其中忠实的态。

</div>

<div data-mb-exercise="ch108-ex05">

**练习 108.5（逆温极限与正负号）。** 对 $H=\operatorname{diag}(0,0,2,5)$，计算 Gibbs 密度当 $\beta\to+\infty$、$\beta\to-\infty$ 的极限，并说明极限何时是固定有限逆温的 KMS 态。

</div>
