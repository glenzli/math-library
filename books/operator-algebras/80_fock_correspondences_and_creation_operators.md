# 第八十章　对应模的 Fock 空间如何把添加一个张量变成算子

对于复 Hilbert 空间，产生算子把一个向量接到张量词的前面，从而构成 Fock 空间上的移位。现在把基础标量改成一般含幺代数，张量词的相邻位置必须通过对应模的平衡关系匹配，产生算子的伴随也不再只是取一个普通数值内积。我们将用内张量积的正性与结合律构造全部次数的模，证明添加和移除首因子的算子确实可伴随，并精确列出它们与基础代数的左右作用所满足的关系。

## 80.1　从真空层开始的模 Fock 空间

固定非零含幺 $C^*$ 代数 $\mathcal A$，设 $E$ 为从 $\mathcal A$ 到自身的对应模，即 Hilbert 右 $\mathcal A$ 模和含幺左表示 $\varphi:\mathcal A\to\mathcal L(E)$。不假设左表示忠实，也不要求 $E$ 有基或有限生成。

令 $E^{\otimes0}=\mathcal A$（标准模，左作用为左乘），$E^{\otimes1}=E$，而高次张量由递归
$$
E^{\otimes(n+1)}=E\otimes_{\mathcal A}E^{\otimes n}
$$
给出，利用[第七十九章](79_interior_tensor_products_and_composition_of_cp_correspondences.md)的结合酉同构理解不同括号。对 $n=0$，单位右对应模关系 $E\otimes_{\mathcal A}\mathcal A\cong E$ 由映射 $x\otimes a\mapsto xa$ 给出：它尊重平衡关系并且
$$
\langle xa,yb\rangle=a^*\langle x,y\rangle b,
$$
与张量内积一致，在 $a=1$ 时覆盖整个 $E$，所以确为酉同构。

各层左作用 $\varphi_n(a)$ 在 $n=0$ 为左乘，$n\ge1$ 为左端张量因子的作用 $\varphi(a)\otimes1$（$n=1$ 就是 $\varphi(a)$）。令
$$
\mathcal F(E)=\bigoplus_{n\ge0}E^{\otimes n}.
$$
这里的可数直和按代数内积平方和范数收敛定义，如第七十三章的构造。这一空间的零次层叫真空层，真空向量为 $\Omega=(1_{\mathcal A},0,\ldots)$。

**命题 80.1（Fock 左表示忠实）。** 逐层作用 $\pi_\infty(a)(\xi_n)=(\varphi_n(a)\xi_n)$ 定义含幺忠实星同态 $\pi_\infty:\mathcal A\to\mathcal L(\mathcal F(E))$。

**证明。** 每层左表示收缩，且对每个 $\xi_n$，
$$
0\le\langle\varphi_n(a)\xi_n,\varphi_n(a)\xi_n\rangle
\le\|a\|^2\langle\xi_n,\xi_n\rangle
$$
由正算子 $\|a\|^2 1-\varphi_n(a)^*\varphi_n(a)$ 的平方根得到。有限尾段的正和因此受到原尾段控制，所以作用于 Fock 模良定义且有界。逐层取 $\varphi_n(a^*)$ 为伴随，有限支撑列上的伴随等式延拓到全部模。乘法、单位关系逐层成立。最后 $\pi_\infty(a)\Omega=(a,0,\ldots)$，若像为零则 $a=0$，故忠实，即使高次层消失或左表示 $\varphi$ 有核。

## 80.2　产生算子的伴随如何移除首项

固定 $x\in E$，拟定义 $T_x$ 为把 $\xi_n$ 送到下一层的 $x\otimes\xi_n$，零次层使用识别 $x\otimes a=xa$。

**定理 80.2（产生与湮灭算子）。** 上面的作用定义 $T_x\in\mathcal L(\mathcal F(E))$，$\|T_x\|=\|x\|$。其伴随移除第一个张量因子：对 $y\in E$，在次数 $n+1$ 的纯张量上有
$$
T_x^*(y\otimes \eta)=\varphi_n(\langle x,y\rangle)\eta,\quad
\eta\in E^{\otimes n},
$$
且作用于真空层的向量时为零。

**证明。** 对每个 $n$，记 $C_{x,n}:E^{\otimes n}\to E^{\otimes(n+1)}$ 为插入 $x$，由张量内积及 $\langle x,x\rangle\le\|x\|^2 1$，
$$
\langle C_{x,n}\xi,C_{x,n}\xi\rangle
=\langle \xi,\varphi_n(\langle x,x\rangle)\xi\rangle
\le\|x\|^2\langle\xi,\xi\rangle.
$$
于是有界性以及在全直和上右移一层的良定义性，由正平方和尾段界同时得到，算子范数不超过 $\|x\|$。反过来在单位向量 $\Omega$ 上，$T_x\Omega$ 的唯一非零分量在一次层且为 $x$，故范数恰为 $\|x\|$。$x=0$ 时也成立。

为构造伴随，先在第 $n+1$ 层的纯张量有限和上写
$$
D_{x,n}\left(\sum_jy_j\otimes\eta_j\right)
=\sum_j\varphi_n(\langle x,y_j\rangle)\eta_j.
$$
直接比较内积有 $\langle C_{x,n}\xi,z\rangle=\langle\xi,D_{x,n}z\rangle$。利用模向量范数公式得 $\|D_{x,n}z\|\le\|x\|\|z\|$，所以此映射与张量代表元无关，延拓为有界伴随 $C_{x,n}^*$。这也证明任何形式上的公式在零范数商上均成立。因各层伴随有一致界，且可伴随算子 $D$ 满足 $D^*D\le\|D\|^2 1$，该界以序形式控制有限尾段平方和。故把它们统一向左降一层并杀掉真空层得到全 Fock 模上的有界算子。有限支撑列上伴随等式成立后延拓，得所求 $T_x^*$。

当 $n=0$ 时上述公式就是 $T_x^* y=\langle x,y\rangle$，属于真空层的代数值内积，与一般高次层公式一致。

## 80.3　产生算子的基本关系与高次张量

**命题 80.3（Toeplitz 对应关系）。** 对 $a\in\mathcal A$、$x,y\in E$，有
$$
T_x^*T_y=\pi_\infty(\langle x,y\rangle),\qquad
\pi_\infty(a)T_x=T_{\varphi(a)x},\qquad
T_x\pi_\infty(a)=T_{xa}.
$$

**证明。** 第一式在任意次数 $n$ 的向量 $\xi$ 上，先插入 $y$ 再按定理 80.2 移除首因子，正好得到 $\varphi_n(\langle x,y\rangle)\xi$。第二式来自左作用在首张量因子上的定义。最后一式在次数 $n\ge1$ 来自平衡关系 $x\otimes \varphi_n(a)\xi=(xa)\otimes\xi$，在真空层来自右模的结合律。有限支撑向量稠密，等式延拓。

依相同机制，对 $n\ge1$ 的张量 $z\in E^{\otimes n}$，有对应的产生算子 $T^{(n)}_z$，在每个次数 $m$ 上将 $\eta$ 送入第 $m+n$ 层的 $z\otimes\eta$。这里使用内张量积的结合酉同构。照定理 80.2 的证明，只需将第一因子 $E$ 替换为 $E^{\otimes n}$，即可同时得到可伴随性与 $\|T^{(n)}_z\|=\|z\|$；对纯张量，
$$
T^{(n)}_{x_1\otimes\cdots\otimes x_n}
=T_{x_1}\cdots T_{x_n}.
$$
因为纯张量有限和稠密且产生映射是等距线性的，$T^{(n)}_z$ 属于由一次产生算子生成的闭代数。它的伴随在低于 $n$ 次的层上为零（这些层与产生算子的值域正交），在第 $n+m$ 层的 $w\otimes\eta$ 上取值为 $\varphi_m(\langle z,w\rangle)\eta$。约定 $T^{(0)}_a=\pi_\infty(a)$。

## 习题

[查看本章题解](SOLUTIONS.md#第八十章)

<div data-mb-exercise="ch80-ex01">

**练习 80.1（标准模的 Fock 退化）。** 取 $E=\mathcal A$，左右作用均为普通乘法。识别每个 $E^{\otimes n}$ 与 $\mathcal A$、整个 Fock 模与标准无限列模，并在该识别下写出 $T_x$。

</div>

<div data-mb-exercise="ch80-ex02">

**练习 80.2（自由有限列的产生关系）。** 取 $E=\mathcal A^r$，$r\ge1$，左作用为逐坐标左乘，令 $e_i$ 为标准列。写出 $T_{e_i}^*T_{e_j}$ 以及 $T_{e_i}^*\Omega$。证明相同长度的两份标准字对应产生算子具有正交关系。

</div>

<div data-mb-exercise="ch80-ex03">

**练习 80.3（真空上的左表示）。** 证明对任何 $\xi\in\mathcal F(E)$，$\pi_\infty(a)$ 不改变次数；计算 $\langle\Omega,\pi_\infty(a)\Omega\rangle$ 和 $\langle\Omega,T_x\Omega\rangle$，说明为何不要求 $\varphi$ 忠实。

</div>

<div data-mb-exercise="ch80-ex04">

**练习 80.4（高次张量可能为零）。** 令 $\mathcal A=\mathbb C\oplus\mathbb C$、$E=\mathbb C$，右作用 $x(a,b)=xa$，右内积 $\langle x,y\rangle=(\bar x y,0)$，左作用 $\varphi(a,b)x=bx$。证明它是对应模且 $E\otimes_{\mathcal A}E=0$，识别其 Fock 模。

</div>

<div data-mb-exercise="ch80-ex05">

**练习 80.5（有序词的移除）。** 取 $E$ 与 $T_x$ 如本章定义。对 $x,y,z,w\in E$，计算 $T_x^*T_yT_z\Omega$ 和 $(T_xT_y)^*(T_zT_w)\Omega$，注意内积值不是复标量。

</div>
