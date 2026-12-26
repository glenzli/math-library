# 第四十章　一个正元何时能给全代数提供逼近单位

在 $c_0$ 中选一个每个坐标都严格大于零、又逐渐趋零的序列，虽然没有可逆元，却可以用连续函数从这一个序列造出整套逼近单位。一般 $C^*$ 代数里的对应条件不是谱离开零点，而是这个正元生成的遗传子代数已经等于原代数。本章用可数逼近、正泛函和非退化表示分别刻画这一条件。

## 40.1　把一列逼近收进一个正元

**定义 40.1（严格正元与可数逼近单位）。** 对 $C^*$ 代数 $\mathcal A$，若 $h\in\mathcal A$ 为正元且 $\operatorname{Her}_{\mathcal A}(h)=\mathcal A$，称 $h$ 是严格正元。若 $\mathcal A$ 有正收缩逼近单位序列，称它是 $\sigma$-有单位的。这里使用[第三十九章](39_hereditary_subalgebras_and_positive_compression.md)的遗传子代数记号。零代数的零元满足定义，零序列也是其逼近单位。

**定理 40.2（一个正元和可数逼近的等价性）。** $\mathcal A$ 是 $\sigma$-有单位的，当且仅当它有严格正元。若 $(e_n)_{n\ge1}$ 是正收缩逼近单位序列，则可取
$$
h=\sum_{n=1}^{\infty}2^{-n}e_n.
\tag{40.1}
$$
反过来，可从严格正元 $h$ 取 $r_m=h(h+m^{-1}1)^{-1}$ 作为逼近单位序列。它在正序下递增。

**证明。** 级数 (40.1) 在范数下绝对收敛；每个部分和为正元，正锥在范数下封闭，因为在忠实表示中每个向量的二次型都保持非负。去掉第 $n$ 项后，剩余和也为正，故 $0\le e_n\le2^n h$。由于 $\operatorname{Her}(h)$ 是包含 $h$ 的遗传子代数，$e_n$ 在其中。对 $a\in\mathcal A$，夹乘判据给 $e_n a e_n\in\operatorname{Her}(h)$，而
$$
\|a-e_n a e_n\|\le\|a-e_n a\|+\|a-ae_n\|\longrightarrow0.
$$
闭性给 $a\in\operatorname{Her}(h)$，故 $h$ 严格正。反向由命题 39.3：这族函数已在 $\operatorname{Her}(h)$ 上给出逼近单位，因它等于 $\mathcal A$，取 $\varepsilon=1/m$ 即可。对固定 $t\ge0$，$t/(t+1/m)$ 随 $m$ 非减，连续函数演算把差的非负性送到原代数，故 $r_m$ 按正序递增。

可分代数按[第三十八章](38_approximate_identities_and_closed_ideals.md)一定 $\sigma$-有单位，非可分代数则不能只凭不可分来判断。有单位本身就足以给出常数逼近单位序列。若含幺代数非零，则其中的严格正元恰是正可逆元：一个方向用 $h^{-1}$ 写出 $a=h(h^{-1}a h^{-1})h$；另一个方向用 $r_m1\to1$，如果 $0\in\sigma(h)$，则函数演算给 $\|1-r_m\|=1$，不可能在范数下趋零。无单位时，$h$ 在单位化的标量商中像为零，因而必在单位化里不可逆，不能沿用含幺判据。

## 40.2　用正泛函与非退化表示检测

**定理 40.3（严格正性的两种检测）。** 对 $h\in\mathcal A_+$，以下条件等价：

1. $h$ 是严格正元。
2. 每个非零有界正线性泛函 $\varphi$ 都满足 $\varphi(h)>0$。
3. 对每个非退化星表示 $\pi:\mathcal A\to\mathcal B(H)$，$\ker\pi(h)=\{0\}$。等价地，$\pi(h)H$ 在 $H$ 中稠密。

**证明。** 若 1 成立而 $\varphi(h)=0$，则 $0\le h^2\le\|h\|h$ 给 $\varphi(h^2)=0$。若 $a\ge0$，有 $0\le hah\le\|a\|h^2$，所以 $\varphi(hah)=0$。用四个正元线性生成一个任意元素，得 $\varphi$ 在 $h\mathcal A h$ 上恒零，再用范数连续性和 1 得 $\varphi=0$。这证明 1 蕴含 2。

若 1 成立，则 $r_m$ 是全代数的逼近单位。若 $\pi(h)\xi=0$，通过多项式逼近 $t/(t+1/m)$（并使多项式在零点取零），得 $\pi(r_m)\xi=0$。而非退化性与命题 38.4 给 $\pi(r_m)\xi\to\xi$，从而 $\xi=0$。这证明了 1 蕴含 3；自伴算子像的正交补是其核，故稠密像和零核等价。

若 1 不成立，因正元线性生成 $\mathcal A$，可取 $a\ge0$ 不在 $\operatorname{Her}(h)$ 中。令 $c_\varepsilon=1-h(h+\varepsilon1)^{-1}$。由命题 39.3 的正元判据，有 $\eta>0$ 及趋于零的正数序列 $\varepsilon_j$，使 $\|c_{\varepsilon_j}a c_{\varepsilon_j}\|\ge\eta$。在 $\mathcal A$ 含幺时用其自身，否则在单位化中，用命题 37.5 对正元 $c_{\varepsilon_j}a c_{\varepsilon_j}$ 取到范数的态 $\omega_j$。令
$$
\psi_j(x)=\omega_j(c_{\varepsilon_j}x c_{\varepsilon_j}).
$$
每个 $\psi_j$ 正且范数至多为一。它满足 $\psi_j(a)\ge\eta$；另一方面，函数演算给
$$
0\le\psi_j(h)\le \|c_{\varepsilon_j}h c_{\varepsilon_j}\|
\le\varepsilon_j/4,
$$
因为 $t\varepsilon_j^2/(t+\varepsilon_j)^2\le\varepsilon_j/4$。由《泛函分析》[第二十三章的 Banach–Alaoglu 定理](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/23_banach_alaoglu_goldstine_and_reflexivity.md)，这列泛函在对偶单位球中有弱星收敛子网，不要求有收敛子列。其极限 $\psi$ 逐点保持正性，且 $\psi(a)\ge\eta$、$\psi(h)=0$，所以它限制到 $\mathcal A$ 是反驳 2 的非零泛函。

同一个 $\psi$ 也给出反驳 3 的表示。它在含幺代数上的单位值正，因为若 $\psi(1)=0$，对 $0\le b\le\|b\|1$ 有 $\psi(b)=0$，继而 $\psi$ 恒零。把它归一化成态，从第三十七章取相应 GNS 表示和循环单位向量 $\xi$，有 $\|\pi(h^{1/2})\xi\|^2=\psi(h)/\psi(1)=0$，故 $\pi(h)\xi=0$。令 $P$ 为 $\pi(\mathcal A)$ 的作用子空间投影，如命题 38.4。若 $P\xi=0$，则 $\pi(a)\xi=0$，与 $\langle\xi,\pi(a)\xi\rangle=\psi(a)/\psi(1)>0$ 矛盾。又 $\pi(h)(I-P)=0$，故 $P\xi$ 是非零核向量。限制到作用子空间得到非退化表示：$\pi(b)\zeta=\pi(b)P\zeta$ 且这些向量张成稠密子空间。于是 3 也失败。零代数时，三个条件分别按定义或空量词成立。

## 40.3　单个忠实表示不够

取 $\mathcal A=\mathcal B(\ell^2(\mathbb N))$ 和上一章的 $he_n=2^{-n}e_n$。恒等表示忠实且非退化，$\pi(h)$ 的核为零，但 $\operatorname{Her}(h)=\mathcal K(\ell^2(\mathbb N))$，并不是 $\mathcal A$。例如商映射到 $\mathcal B(H)/\mathcal K(H)$ 后，$h$ 消失而 $I_H$ 不消失。用命题 37.5 在非零含幺商上取一个态再拉回，就得到在 $h$ 上取零的非零正泛函。这正是定理 40.3 将量词放在所有非退化表示上的原因。

## 习题

[查看本章题解](SOLUTIONS.md#第四十章)

<div data-mb-exercise="ch40-ex01">

**练习 40.1（按两个直和分量检测）。** 设 $\mathcal A=c_0(\mathbb N)\oplus M_2(\mathbb C)$，按分量运算，范数取较大者。给定 $h=((s_j)_{j\ge1},B)\ge0$，证明它严格正当且仅当每个 $s_j>0$ 且 $B$ 可逆。写出 $r_m$ 在两个分量的表达式，说明可能出现 $\inf_j s_j=0$。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2（不可数 Hilbert 基上的紧算子）。** 对不可数集合 $S$，令 $H=\ell^2(S)$。证明 $\mathcal K(H)$ 没有逼近单位序列，并推导它没有严格正元。提示：每个紧算子的像闭包可分；可数个这样的闭包的闭线性张成仍可分。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3（忠实表示漏掉一个点态读数）。** 在 $\mathcal A=C([0,1])$ 上取 Lebesgue 测度下的乘法表示，$h(t)=t$。证明表示忠实且非退化，$\pi(h)$ 单射但不满射，同时给一个正泛函证明 $h$ 不是严格正元。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4（逼近单位为何不在整个单位球上一致）。** 设 $\mathcal A$ 非零、无单位，$h$ 严格正。证明对每个 $\varepsilon>0$，
$$
\sup_{\|x\|\le1}\|x-x h(h+\varepsilon1)^{-1}\|=1.
$$
这里 $x$ 遍历 $\mathcal A$，不是遍历单位化。提示：回到第三十七章单位化的左乘范数定义。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5（把正泛函延到单位化）。** 设 $\varphi$ 是无单位 $C^*$ 代数 $\mathcal A$ 上的有界正线性泛函，$(e_\alpha)_\alpha$ 是正收缩逼近单位。证明 $\varphi(e_\alpha)\to\|\varphi\|$，再证明 $\widetilde\varphi(x+\lambda1)=\varphi(x)+\lambda\|\varphi\|$ 是等范的正线性延拓。

</div>
