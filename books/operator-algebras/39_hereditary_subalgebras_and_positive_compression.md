# 第三十九章　正元的压缩怎样确定一个遗传子代数

矩阵中的一个投影选择了一个子空间，压缩之后仍能在那个子空间里做完整的矩阵运算。换成没有谱隙的正元，零谱点可能无法用连续函数分离，也未必能直接在原代数中写出相应投影。本章用正元的夹乘代替投影，刻画由一个正元产生的最小遗传子代数，并解释为什么只知道它在 Hilbert 空间上的支撑，仍不足以直接读出这个范数闭包。

## 39.1　从序的封闭性读出夹乘

**定义 39.1（遗传子代数）。** 设 $\mathcal A$ 是 $C^*$ 代数。一个闭星子代数 $\mathcal D\subseteq\mathcal A$ 称为遗传的，若对每个 $d\in\mathcal D$ 和 $a\in\mathcal A$，只要 $0\le a\le d$，就有 $a\in\mathcal D$。这里用的是 $\mathcal A$ 的正序，不要求 $\mathcal D$ 与 $\mathcal A$ 共享单位。对同一自伴元，$\mathcal D$ 内的正性与在 $\mathcal A$ 内的正性一致：非平凡方向在单位化中对正函数取平方根，以函数在零点为零保证所得平方根留在 $\mathcal D$。后一句可用无常数项的多项式一致逼近该函数，具体做法是从逼近多项式减去其在零点的值。

**定理 39.2（夹乘判据）。** 一个闭星子代数 $\mathcal D\subseteq\mathcal A$ 遗传，当且仅当对于任意 $x,y\in\mathcal D$ 和 $a\in\mathcal A$，都有 $xay\in\mathcal D$。

**证明。** 若 $\mathcal D$ 遗传且 $a\ge0$，则
$$
0\le z^*az\le\|a\|z^*z,\qquad z\in\mathcal D.
$$
右端在 $\mathcal D$，故 $z^*az$ 在 $\mathcal D$。对 $u,v\in\mathcal D$，在 $z=u+i^kv$（$k=0,1,2,3$）时展开这个夹乘。取系数 $i^{-k}/4$ 的和，只保留 $u^*av$，所以 $u^*av\in\mathcal D$。每个元素是四个正元的复线性组合：先取实部和虚部，再对两个自伴元分别取正部和负部。由线性性及可在 $\mathcal D$ 中取伴随，得到一般的 $xay\in\mathcal D$。

反过来，设 $\mathcal D$ 满足夹乘条件，且 $0\le a\le d$、$d\in\mathcal D$。由[第三十八章](38_approximate_identities_and_closed_ideals.md)取 $\mathcal D$ 的正收缩逼近单位 $(e_\alpha)_\alpha$，令 $c_\alpha=1-e_\alpha$。夹乘保序和正元范数的单调性给
$$
\|c_\alpha a^{1/2}\|^2
=\|c_\alpha a c_\alpha\|
\le\|c_\alpha d c_\alpha\|
\le\|d c_\alpha\|\longrightarrow0.
$$
由 $\|c_\alpha a\|\le\|c_\alpha a^{1/2}\|\|a^{1/2}\|$ 及取伴随，同样有 $\|a c_\alpha\|\to0$。具体地，
$$
a-e_\alpha a e_\alpha=c_\alpha a+e_\alpha a c_\alpha\longrightarrow0.
$$
每个 $e_\alpha a e_\alpha$ 在 $\mathcal D$ 中，闭性给 $a\in\mathcal D$，因此反向成立。

闭双侧理想满足这个判据，所以都是遗传的；反之未必。若 $p=p^*=p^2\in\mathcal A$，角代数 $p\mathcal A p=\{a\in\mathcal A: pap=a\}$ 闭且满足夹乘判据。在 $M_2(\mathbb C)$ 中取 $p=E_{11}$，则 $E_{21}p=E_{21}$ 不在角代数中，所以该角不是双侧理想。

## 39.2　从一个正元造出最小的遗传子代数

**命题 39.3（正元产生的遗传子代数）。** 对 $h\ge0$，定义
$$
\operatorname{Her}_{\mathcal A}(h)=\overline{\{h a h:a\in\mathcal A\}}^{\,\|\cdot\|}.
\tag{39.1}
$$
它是包含 $h$ 的最小遗传子代数。令 $r_\varepsilon=h(h+\varepsilon1)^{-1}$，$\varepsilon>0$，则 $r_\varepsilon$ 是其中的正收缩逼近单位。对任意 $a\in\mathcal A$，
$$
a\in\operatorname{Her}_{\mathcal A}(h)
\quad\Longleftrightarrow\quad
\lim_{\varepsilon\downarrow0}\|a-r_\varepsilon a r_\varepsilon\|=0.
\tag{39.2}
$$
若 $a\ge0$，还等价于 $\|(1-r_\varepsilon)a(1-r_\varepsilon)\|\to0$。

**证明。** $h\mathcal A h$ 对伴随和乘法封闭：两个这样的元素相乘，结果为 $h(a h^2 b)h$。它还满足 $(h\mathcal A h)\mathcal A(h\mathcal A h)\subseteq h\mathcal A h$，因为中间多出的系数仍在 $\mathcal A$。取范数闭包后，定理 39.2 给出遗传性。对 $\mathcal A$ 的正收缩逼近单位 $(e_\alpha)_\alpha$，有 $h e_\alpha h\to h^2$，所以 $h^2$ 属于闭包。再取正平方根得 $h$ 属于闭包。任何包含 $h$ 的遗传子代数都必须根据夹乘判据包含 $h\mathcal A h$ 及其闭包，故 (39.1) 最小。

$r_\varepsilon$ 是 $h$ 的连续函数，函数在 $0$ 为零，故 $r_\varepsilon\in\operatorname{Her}_{\mathcal A}(h)$；函数在 $[0,\infty)$ 取值在 $[0,1]$，所以它是正收缩。函数演算给
$$
\|h-r_\varepsilon h\|
=\max_{t\in\sigma(h)}\frac{\varepsilon t}{t+\varepsilon}
\le\varepsilon.
$$
它与 $h$ 交换，因此也有右侧估计。对 $hbh$，左、右乘 $r_\varepsilon$ 的误差均不超过 $\varepsilon\|b\|\|h\|$；收缩性将收敛推广到闭包。这证明 (39.2) 的正向。反向则用每个 $r_\varepsilon a r_\varepsilon$ 都属于 $h\mathcal A h$：把两个 $h$ 放在外面，括号中的 $(h+\varepsilon1)^{-1}a(h+\varepsilon1)^{-1}$ 属于原代数。

当 $a\ge0$ 时，设 $c_\varepsilon=1-r_\varepsilon$，则 $\|c_\varepsilon a c_\varepsilon\|=\|c_\varepsilon a^{1/2}\|^2$。若这个范数趋零，两侧单乘误差也趋零，分解 $a-r_\varepsilon a r_\varepsilon=c_\varepsilon a+r_\varepsilon a c_\varepsilon$ 即得 (39.2) 的条件。若 $a$ 已属于遗传子代数，则 $\|c_\varepsilon a c_\varepsilon\|\le\|c_\varepsilon a\|\to0$。$h=0$ 时 $r_\varepsilon=0$，这些条件都退化为 $a=0$。

## 39.3　支撑到了全空间，为什么仍只得到紧算子

设 $H=\ell^2(\mathbb N)$，$he_n=2^{-n}e_n$，$\mathcal A=\mathcal B(H)$。$h$ 是有限秩截断的范数极限，故每个 $hah$ 都紧，从而 $\operatorname{Her}_{\mathcal A}(h)\subseteq\mathcal K(H)$。但若 $E_{ij}$ 将 $e_j$ 送到 $e_i$，则 $h(2^{i+j}E_{ij})h=E_{ij}$。有限坐标矩阵在 $\mathcal K(H)$ 中范数稠密：按第三十八章练习 38.4 对任一紧算子 $k$ 有 $p_n k p_n\to k$。因此 $\operatorname{Her}_{\mathcal A}(h)=\mathcal K(H)$。与此同时，每个 $e_n$ 都属于 $h$ 的像，$h$ 的像闭包是整个 $H$，相应的支撑投影为 $I_H$，但 $I_H\mathcal B(H)I_H=\mathcal B(H)$。这里差别在于是先按范数闭合 $h\mathcal A h$，还是只记录它能在什么向量空间上作用；无限维时二者不应混用。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1（对角矩阵的角）。** 在 $M_3(\mathbb C)$ 中取 $h=\operatorname{diag}(2,0,1)$。写出 $\operatorname{Her}(h)$ 的全部矩阵形状及其单位，判断 $E_{12}$ 是否在其中。若 $a$ 是此角中的正元，证明 $a\le\|a\|h$。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2（有相同单位的子代数）。** 证明在非零含幺 $C^*$ 代数中，包含原单位的遗传子代数只能是整个代数。用 $M_2(\mathbb C)$ 中的对角子代数和一个秩一投影直接展示遗传性质怎样失败。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3（在零点失去单位）。** 在 $\mathcal A=C([0,1])$ 中取 $h(t)=t$。证明 $\operatorname{Her}(h)=\{f:f(0)=0\}$，并证明这个代数没有单位。再比较 $h$ 与 $k(t)=t^2$：二者产生的遗传子代数相同，是否存在有限常数 $C\ge0$ 使 $h\le Ck$？

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4（平方与序比较）。** 若 $0\le h\le k$，证明 $\operatorname{Her}(h)\subseteq\operatorname{Her}(k)$。对任意 $\gamma>0$，证明 $\operatorname{Her}(h^\gamma)=\operatorname{Her}(h)$。说明 $\gamma=0$ 若定义成原代数中的单位，第二个结论如何失败。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5（支撑相同但逼近方式不同）。** 在 39.3 节的例子中，求 $r_\varepsilon e_n$ 及 $\|I_H-r_\varepsilon\|$。证明 $r_\varepsilon\to I_H$ 强收敛，并用 (39.2) 再次说明 $I_H$ 不属于 $\operatorname{Her}(h)$。对 $p_n$ 投影到前 $n$ 个坐标的情况，给出 $\|p_n-r_\varepsilon p_n r_\varepsilon\|$ 的精确值。

</div>
