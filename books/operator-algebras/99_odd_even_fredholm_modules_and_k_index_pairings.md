# 第九十九章　奇偶 Fredholm 模如何检测酉类和投影类

K 理论为代数保存了稳定酉元与稳定投影的类，但它们本身不直接给出可以在某个表示上计算的缺陷。为此可引入两种表示数据：一份与表示模紧交换的正交投影，或者两份表示之间的一个模 Fredholm 准酉算子。前者把酉元压缩成 Fredholm 算子，后者把代数的投影变成源模和目标模的压缩空间。借助上一章的跨模指数可以验证这些计算尊重稳定等价与群运算，形成奇偶两种 K 理论配对。

## 99.1　奇模的投影压缩数据

设 $\mathcal A,\mathcal C$ 为非零含幺 $C^*$ 代数，分别作为模的基础代数和被研究的代数。设 $E$ 为可数生成 Hilbert $\mathcal A$ 模，$\rho:\mathcal C\to\mathcal L(E)$ 为含幺星表示，$P=P^*=P^2\in\mathcal L(E)$ 满足
$$
[P,\rho(c)]\in\mathcal K(E)\qquad(c\in\mathcal C).
$$
这里的 $[P,\rho(c)]=P\rho(c)-\rho(c)P$ 是交换子。将这类数据称为归一化的奇 Fredholm 模数据；若取自伴酉 $F_0=2P-1$，等价地 $[F_0,\rho(c)]$ 模紧。我们在本章使用真正投影 $P$，而不处理一般只有模紧意义下投影性质的数据归一化。

对 $u\in U_n(\mathcal C)$，取 $P_n=\operatorname{diag}(P,\ldots,P)$ 作用于 $E^n$，定义
$$
T_u=P_n\rho^{(n)}(u)P_n\big|_{P_n E^n}
$$
为压缩模上的可伴随算子。逐矩阵的交换子 $[P_n,\rho^{(n)}(u)]$ 为模紧，因为每块均模紧；有限块矩阵的紧性可逐块核对（第九十章已经在标准模上论证，其秩一嵌入证明适用于一般有限直和模）。

**命题 99.1（被压缩的酉元 Fredholm）。** $T_u$ 是 $P_n E^n$ 上的跨模 Fredholm 算子，并且 $T_{u^*}$ 是其参数逆。

**证明。** 压缩算子的伴随为 $T_u^*=T_{u^*}$，因为 $P_n$ 是自伴投影且 $\rho^{(n)}$ 为星同态。写 $V=\rho^{(n)}(u)$，则 $V$ 酉。对每个可伴随 $V$ 与 $P_n$ 的模紧交换子，
$$
(1-P_n)VP_n=(1-P_n)(VP_n-P_nV)
$$
模紧。同样对 $V^*$ 也成立。因此
$$
T_u T_{u^*}-1_{P_n E^n}
=-P_n V(1-P_n)V^* P_n\big|_{P_n E^n}
$$
是模紧，另一乘积同理。这些跨模角上的模紧性由秩一算子压缩为秩一算子及范数极限得到。故定义的两侧参数逆关系成立。

## 99.2　奇模与第一 K 群的指标配对

**定理 99.2（奇模指标配对）。** 上述奇数据诱导良定义的群同态
$$
K_1(\mathcal C)\longrightarrow K_0(\mathcal A),
\qquad [u]\longmapsto \operatorname{ind}_{\mathcal A}(T_u).
$$

**证明。** 固定矩阵大小的范数连续酉路径给固定压缩模上的范数连续 Fredholm 路径（命题 99.1），故由定理 98.3 指数不变。补单位矩阵会增加一个压缩模的恒等算子，指数为零；块直和指数相加。于是映射对稳定酉元类良定义且保持其由块直和定义的加法，因此为群同态。

还可以直接比较同样大小的酉元乘积：若 $V=\rho^{(n)}(u)$、$W=\rho^{(n)}(v)$，则
$$
T_{uv}-T_uT_v=P_nV(1-P_n)WP_n\big|_{P_nE^n}
$$
模紧，故指数乘法公式与模紧扰动不变性也给 $\operatorname{ind}(T_{uv})=\operatorname{ind}(T_u)+\operatorname{ind}(T_v)$。这个式子展示了乘法缺陷如何正好被模紧误差吸收。

作为具体例子，令 $\mathcal A=\mathbb C$、$\mathcal C=C(\mathbb T)$，在 $\ell^2(\mathbb Z)$ 上以双边移位 $Ue_j=e_{j+1}$ 实现圆周坐标函数的表示。令 $P$ 为 $j\ge0$ 的正交投影。$[P,U]$ 仅在 $e_{-1}$ 上非零（其像为 $e_0$），故秩一；由乘积的交换子规则，$[P,U^k]$ 对每个整数 $k$ 都有限秩（对负次使用伴随或逆元）。对三角多项式及其一致范数极限，交换子因此紧，所以得到上述奇数据。压缩 $PUP$ 在 $P E$ 上恰为单边右移，其指数为 $-1$。因而该配对将圆周坐标的绕数生成元送到负整数生成元。这是 Toeplitz 指数的 Fredholm 模表达。

## 99.3　偶模的数据与投影压缩

现在给两个可数生成 Hilbert $\mathcal A$ 模 $E_0,E_1$、含幺表示 $\rho_j:\mathcal C\to\mathcal L(E_j)$，以及 $V\in\mathcal L(E_0,E_1)$，满足
$$
V^*V-1_{E_0}\in\mathcal K(E_0),\qquad
VV^*-1_{E_1}\in\mathcal K(E_1),
$$
$$
V\rho_0(c)-\rho_1(c)V\in\mathcal K(E_0,E_1)\qquad(c\in\mathcal C).
$$
这是一份归一化的偶 Fredholm 模数据：$V$ 在模紧意义下实现两份表示的酉同构。伴随交织等式同时成立，因为对 $c^*$ 写原式再取伴随，即得 $\rho_0(c)V^*-V^*\rho_1(c)\in\mathcal K(E_1,E_0)$。

给 $p\in M_n(\mathcal C)$ 的投影，令 $P=\rho_0^{(n)}(p)$、$Q=\rho_1^{(n)}(p)$，它们作用在两个不同的直和模上。再用 $V_n$ 表示 $n$ 份 $V$ 的对角算子，定义跨模压缩
$$
V_p=Q V_nP\big|_{P E_0^n}:P E_0^n\to Q E_1^n.
$$

**命题 99.3（投影压缩为跨模 Fredholm）。** 在上述假设下，$V_p$ 为 Fredholm，且 $V_p^*$ 可作为参数逆。

**证明。** 由于 $P,Q$ 都自伴，压缩的伴随就是 $P V_n^*Q$。由交织式逐块有 $V_nP-QV_n$ 模紧，取伴随后相应式也成立。故
$$
P V_n^* Q V_nP-P
\equiv P V_n^* V_nP-P\equiv0,
$$
其中第一步用 $QV_nP\equiv V_nP$，第二步用 $V_n^*V_n\equiv1$。另一边同样，
$$
Q V_nP V_n^*Q-Q\equiv Q V_nV_n^*Q-Q\equiv0 .
$$
限制到相应的闭投影子模后，$P,Q$ 分别是两份源与目标的恒等算子，而模紧误差限制后仍紧（用跨模秩一压缩公式）。所以两条同余就是跨模 Fredholm 参数逆关系。

这正是上一章推广到不同源目标的意义：$P$ 和 $Q$ 来自不同表示，其像模未必同构，因此不应仅把 $V_p$ 当成一个相同源目标空间上的可逆算子。

## 99.4　偶模与第零 K 群的指标配对

**定理 99.4（偶模指标配对）。** 上述偶数据诱导良定义群同态
$$
K_0(\mathcal C)\longrightarrow K_0(\mathcal A),\qquad
[p]\longmapsto\operatorname{ind}_{\mathcal A}(V_p).
$$

**证明。** 首先对投影稳定等价核对指数。补零后压缩模只增加零模，不改变指数；所以可设 $p,q$ 在适当的相同矩阵大小 $n$ 内，且 $s^*s=p,ss^*=q$。令 $U_0$ 为 $\rho_0^{(n)}(s)$ 限制于 $p$ 像模所得的酉模同构到 $q$ 像模，$U_1$ 在表示 $\rho_1$ 一侧同样定义。酉性来自两条部分等距初始最终投影式，即逆映射为限制的 $\rho_j^{(n)}(s^*)$。

令 $P'=\rho_0^{(n)}(q)$、$Q'=\rho_1^{(n)}(q)$。由逐矩阵的模紧交织关系及 $s p=s=q s$，在 $p$ 像模上有
$$
V_q U_0
=Q'V_n\rho_0^{(n)}(s)P
\equiv Q'\rho_1^{(n)}(s)V_n P
=\rho_1^{(n)}(s) Q V_n P
=U_1 V_p.
$$
这里 $Q'\rho_1^{(n)}(s)=\rho_1^{(n)}(s)Q$。因此 $V_q\equiv U_1V_pU_0^*$，由定理 98.3 的酉同构与紧扰动不变性，它们指数相同。于是指标只依赖于稳定投影类。

对于块直和投影，压缩算子正是两个压缩算子的块直和，指数由定理 98.3 相加。因而有从投影幺半群 $V(\mathcal C)$ 到 $K_0(\mathcal A)$ 的加法映射，通过形式差延拓为群同态，所需结论成立。

例如若 $\mathcal A=\mathbb C$，$\mathcal C=\mathbb C\oplus\mathbb C$，$E_0=E_1=\mathbb C$，令 $\rho_0,\rho_1$ 分别读取第一、第二分量，$V=0$。这两份空间均有限维，全部算子紧，所以偶数据的所有紧误差条件成立。对任何矩阵投影 $p=(p_0,p_1)$，$V_p$ 为零算子，从 $\rho_0(p)$ 的像到 $\rho_1(p)$ 的像；由练习 98.2 指数恰为 $\operatorname{rank}p_0-\operatorname{rank}p_1$。因此这一配对检测两个中心分量的秩差。

本章构造的是给定归一化 Fredholm 模数据的具体指数配对。它还不是一般 Kasparov 双函子的定义与乘积理论：尚未研究 Fredholm 模数据的充分等价关系、退化对象的消除及任意两份循环的乘积。上述结果为进一步进入那些构造提供了可验证的 K 群入口。

## 习题

[查看本章题解](SOLUTIONS.md#第九十九章)

<div data-mb-exercise="ch99-ex01">

**练习 99.1（Hardy 压缩的整数幂）。** 在 99.2 节的奇 Fredholm 模例子中，求圆周坐标函数的 $k$ 次幂（$k\in\mathbb Z$）配对值，解释正、负次幂压缩后的移位方向。

</div>

<div data-mb-exercise="ch99-ex02">

**练习 99.2（紧投影数据的零奇配对）。** 若奇数据中 $P\in\mathcal K(E)$，证明该奇模对任意 $K_1(\mathcal C)$ 元素的指数配对为零。

</div>

<div data-mb-exercise="ch99-ex03">

**练习 99.3（零与单位的偶配对）。** 对任意 99.3 节的偶数据，计算投影 $p=0$ 与 $p=1_\mathcal C$ 的配对值，指出单位类的值与原 $V$ 的跨模指数之间的关系。

</div>

<div data-mb-exercise="ch99-ex04">

**练习 99.4（两个完全相同表示的偶数据）。** 令 $E_0=E_1=E$、$\rho_0=\rho_1=\rho$，并取 $V=1_E$。证明这是偶数据并且整个偶配对同态为零。

</div>

<div data-mb-exercise="ch99-ex05">

**练习 99.5（有限维偶数据区分两个分量）。** 沿用 99.4 节末的 $\mathcal C=\mathbb C\oplus\mathbb C$ 有限维表示，求两个中心投影 $(1,0)$、$(0,1)$ 和单位 $(1,1)$ 的配对值，并对任意 $K_0(\mathcal C)$ 类用秩坐标写出指标公式。

</div>
