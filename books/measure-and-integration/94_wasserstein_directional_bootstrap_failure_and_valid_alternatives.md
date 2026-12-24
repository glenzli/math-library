# 第九十四章 Wasserstein-1 方向 Bootstrap 的失效判据与有效改良

上一章已经证明 Bootstrap 经验分布函数的条件桥极限。对于平滑函数统计量，这通常足以导出正确的 Bootstrap 分布；但 Wasserstein-1 距离恰含有绝对值，两个总体分布函数相等的地方可能存在不可微性。本章严格刻画普通 Bootstrap 何时失效，并证明两种仍然可用的替代方案：小于原样本量的重新抽样，以及针对方向导数的数值扰动。

## 94.1 距离的方向映射与一致逼近

设 $\mu_n$ 来自分布函数 $F$ 的独立样本，固定目标分布函数 $G$，二者具有有限一阶矩且 $J(F)<\infty$。记 $D=F-G\in L^1(\mathbb R)$，$E_0=\{x:F(x)=G(x)\}$。对 $h\in L^1(\mathbb R)$ 定义

$$
\Psi_t(h)=\frac{\|D+t h\|_1-\|D\|_1}{t},\quad t>0,
$$

以及

$$
\Psi(h)=\int_{\mathbb R\setminus E_0}\operatorname{sgn}(D(x))h(x)dx+\int_{E_0}|h(x)|dx.
$$

由绝对值的 Lipschitz 性，所有 $\Psi_t$ 和 $\Psi$ 都是 $1$-Lipschitz 映射，且其绝对值不超过 $\|h\|_1$。点态方向导数与支配收敛给 $\Psi_t(h)\to\Psi(h)$ 对每个固定 $h$ 成立。

**引理（紧集上一致方向展开）。** 对 $L^1$ 的任意紧子集 $K$，

$$
\sup_{h\in K}|\Psi_t(h)-\Psi(h)|\longrightarrow0 \quad(t\downarrow0).
$$

**证明。** 取 $K$ 的有限 $\epsilon$-网 $h_1,\ldots,h_m$。对网中每个点，误差随 $t\to0$ 消失；任意 $h\in K$ 的误差与网点误差之差至多 $2\epsilon$，因为两个映射都是 $1$-Lipschitz。令 $\epsilon\downarrow0$ 即得结论。

因此若 $H_n$ 是紧的 $L^1$ 随机元素序列（即其分布族紧），$t_n\downarrow0$，则 $\Psi_{t_n}(H_n)-\Psi(H_n)\to0$ 依概率：先用紧集使 $H_n$ 落在其外的概率任意小，再用引理作一致控制。这给出了方向展开与随机输入联合变化所需的数学依据，而不只是在某个确定方向上求导。

由第93章，$U_n\Rightarrow U=B(F)$，所以原统计量

$$
Z_n=\sqrt n(W_1(\mu_n,\nu)-W_1(\mu,\nu))=\Psi_{n^{-1/2}}(U_n)
\Longrightarrow Z=\Psi(U).
$$

这也从过程极限重新得到第91章的结论。

## 94.2 普通 Bootstrap 的无条件极限

取 $m=n$，$V_n=\sqrt n(F_{n,n}^*-F_n)$。Bootstrap 重抽样的距离中心化统计量为

$$
Z_n^*=\sqrt n\big(W_1(\mu_{n,n}^*,\nu)-W_1(\mu_n,\nu)\big).
$$

注意它以经验距离而非总体距离为中心。因此准确关系为

$$
Z_n^*=\Psi_{n^{-1/2}}(U_n+V_n)-\Psi_{n^{-1/2}}(U_n).
$$

由第93章联合极限 $(U_n,V_n)\Rightarrow(U,U')$，其中 $U'$ 为独立同分布副本，以及前一节紧集一致展开，当不区分条件数据时，

$$
Z_n^*\ \Longrightarrow\ Z_{\rm ord}^*:=\Psi(U+U')-\Psi(U).
$$

一般并非 $\Psi(U')$。特别，如果方向映射 $\Psi$ 是线性的，那么二者恰好相同；如果相等集合 $E_0$ 上存在非退化采样波动，则非线性的绝对值项很可能使极限改变。

## 94.3 普通 Bootstrap 的充要有效性判据

定义相等集合上的桥质量

$$
J_0=\int_{E_0}\sqrt{F(x)(1-F(x))}\,dx .
$$

**定理（普通 Bootstrap 判据）。** 在上述条件下，普通 Bootstrap 的条件分布收敛到 $Z=\Psi(U)$ 的分布（以有界 Lipschitz 距离依概率收敛），当且仅当 $J_0=0$。

**证明（充分性）。** 若 $J_0=0$，由 $\mathbb E|U(x)|=\sqrt{2/\pi}\sqrt{F(x)(1-F(x))}$ 和 Tonelli，

$$
\int_{E_0}|U(x)|dx=0\quad\text{几乎处处},
$$

独立副本 $U'$ 同样成立。因而 $\Psi(U+U')-\Psi(U)-\Psi(U')=0$ 几乎处处：相等集合上的三个绝对值积分均为零，其余部分本来就是线性的。

由联合过程收敛及紧集一致展开，

$$
Z_n^*-\Psi(V_n)=
\Psi(U_n+V_n)-\Psi(U_n)-\Psi(V_n)+o_{\mathbb P}(1)\longrightarrow0
$$

依概率，因为右侧前三项的连续映射极限为零。而对任一允许的有界 Lipschitz 测试函数 $h$，

$$
|\mathbb E_*h(Z_n^*)-\mathbb E_*h(\Psi(V_n))|
\le\mathbb E_*[\min(2,|Z_n^*-\Psi(V_n)|)] .
$$

括号内的无条件期望趋零，因为被积量有界且依概率趋零。因此右端依 Markov 不等式依概率趋零，且对所有允许的 $h$ 统一。第93章的条件桥极限加上 $\Psi$ 的 $1$-Lipschitz 性保证 $\Psi(V_n)$ 的条件分布趋于 $\Psi(U)$，三角不等式完成充分性证明。

**证明（必要性）。** 若 $J_0>0$，记 $m_0=\mathbb E\Psi(U)=\sqrt{2/\pi}J_0>0$（线性部分均值为零）。由于独立中心 Gaussian 桥的和满足 $U+U'\stackrel{d}{=}\sqrt2 U$，且 $\Psi$ 对非负标量正齐次，

$$
\mathbb E Z_{\rm ord}^*=(\sqrt2-1)m_0\ne m_0 .
$$

这两个极限随机变量都可积，因为 $J(F)<\infty$ 且 $\Psi$ 受 $L^1$ 范数控制，因此它们的分布不同。

若普通 Bootstrap 条件分布依概率趋于 $Z$ 的分布，则对所有允许的有界 Lipschitz 测试函数取无条件期望，借助距离的统一有界性，可知 $Z_n^*$ 的无条件分布也必须趋于 $Z$；这与第94.2节已经获得的不同无条件极限矛盾。因此普通 Bootstrap 不一致。

定理得证。注意必要性比较的是两个已确立的弱极限的期望，并非从弱收敛直接断言任意无界测试函数的期望收敛。

例如 $F=G$ 为同一个非退化 Bernoulli 分布，则 $J_0=J(F)>0$，原统计量非负且极限为正态绝对值；普通 Bootstrap 极限可取负值。反之若 $F(x)\ne G(x)$ 在 Lebesgue 几乎处处的非退化波动区域成立，则 $J_0=0$，普通 Bootstrap 是有效的。

## 94.4 小样本 Bootstrap

取 $m=m_n\to\infty$，且 $m_n/n\to0$。重新抽样仍以全部 $n$ 个原始数据的经验分布为总体，只将重新抽样数改成较小的 $m$。定义

$$
Z_{n,m}^*=\sqrt m\big(W_1(\mu_{n,m}^*,\nu)-W_1(\mu_n,\nu)\big).
$$

其精确关系为

$$
Z_{n,m}^*=\Psi_{m^{-1/2}}\big(V_{n,m}+\sqrt{m/n}U_n\big)
-\Psi_{m^{-1/2}}(\sqrt{m/n}U_n).
$$

因为 $\sqrt{m/n}U_n\to0$ 依概率（$U_n$ 在 $L^1$ 中紧），用 $\Psi_t$ 的统一 Lipschitz 性与 $\Psi_t(0)=0$，

$$
|Z_{n,m}^*-\Psi_{m^{-1/2}}(V_{n,m})|\le2\sqrt{m/n}\|U_n\|_1\to0
$$

依概率。第93章的联合极限保证 $V_{n,m}$ 紧，由紧集一致方向展开，$\Psi_{m^{-1/2}}(V_{n,m})-\Psi(V_{n,m})\to0$。因此 $Z_{n,m}^*-\Psi(V_{n,m})\to0$，重复前一节的条件测试函数估计就得到

$$
d_{\rm BL}(\mathcal L_*(Z_{n,m}^*),\mathcal L(Z))\longrightarrow0
\quad\text{依概率}.
$$

这一结论不需要 $J_0=0$；因为 $m/n\to0$，原估计的局部漂移在 Bootstrap 方向尺度上消失。它校准的是原统计量的平方根样本量极限，不是把原始 $n$ 样本距离直接当成 $m$ 样本距离。

## 94.5 数值方向微分 Bootstrap

也可以保留重新抽样数 $m=n$，但不将其直接代入距离统计量。取确定性带宽 $h_n>0$，满足 $h_n\to0,\sqrt n h_n\to\infty$，定义

$$
Z_n^{\rm num}=
\frac{\|F_n-G+h_n V_n\|_1-\|F_n-G\|_1}{h_n}.
$$

这里 $F_n+h_nV_n$ 不必是分布函数；这是对 $L^1$ 范数泛函作方向差分，不应将第一项无条件解释成某两个概率分布的 Wasserstein 距离。

令 $w_n=U_n/(\sqrt n h_n)$，则

$$
Z_n^{\rm num}=\Psi_{h_n}(w_n+V_n)-\Psi_{h_n}(w_n).
$$

同小样本情形，$w_n\to0$ 依概率，故上式与 $\Psi_{h_n}(V_n)$ 之差不超过 $2\|w_n\|_1\to0$。通过紧集展开和条件桥极限，得到

$$
d_{\rm BL}(\mathcal L_*(Z_n^{\rm num}),\mathcal L(Z))\to0
\quad\text{依概率}.
$$

例如 $h_n=n^{-1/4}$ 满足所需两条件。若取 $h_n=n^{-1/2}$，恰回到普通 Bootstrap 统计量，因此在非光滑情形不能任意缩小差分带宽。

两种改良方法都保留了第91章真实的方向映射 $\Psi$：它们只消除经验中心偏移在方向尺度上的影响，而没有把绝对值的非线性导数替换成错误的线性化。

## 习题

<div data-mb-exercise="ch94-ex01">

用有限 $\epsilon$-网证明紧集一致方向展开。若随机 $H_n$ 的分布族紧，严格证明 $\Psi_{t_n}(H_n)-\Psi(H_n)\to0$ 依概率。

</div>
<div data-mb-exercise="ch94-ex02">

取 $F=G$ 为取值0或1、各概率 $1/2$ 的 Bernoulli 分布。明确计算 $Z$ 与普通 Bootstrap 的无条件极限，并证明后者取严格负值的概率为正。

</div>
<div data-mb-exercise="ch94-ex03">

取 $F$ 为取值0或1、$\mathbb P(X=0)=p\in(0,1)$ 的分布，$G$ 为相同两点上 $\mathbb P(Y=0)=q\in(0,1)$ 的分布。计算 $J_0$，讨论 $p=q$ 和 $p\ne q$ 条件下的普通 Bootstrap 有效性。

</div>
<div data-mb-exercise="ch94-ex04">

从 $Z_{n,m}^*$ 的精确差分关系证明当 $m/n\to0$ 时经验中心偏移误差趋零，并用条件测试函数估计完成条件一致性证明。

</div>
<div data-mb-exercise="ch94-ex05">

令数值微分带宽 $h_n=n^{-\alpha}$。求本章给出的带宽条件的 $\alpha$ 范围，并证明在 $\alpha=1/2$ 时数值微分统计量恰等于普通 Bootstrap 统计量。为什么结果不能直接理解为对任何带宽都有效？

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
