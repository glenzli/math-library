# 第四十八章　把两个代数放在一起，为什么会有两种张量范数

给两个具体算子代数，各自作用在一份 Hilbert 空间上，可让它们在两份空间的张量积上分别作用。但也可以不分开空间，只要求两组算子在同一空间里逐个交换。两种要求对应两种范数；首先要证明前一种不因选了不同的忠实表示而改变，才能有意义地询问两者是否相等。

## 48.1　空间实现与最小范数

本章的 $\mathcal A,\mathcal B$ 都是非零含幺 $C^*$ 代数，星表示默认保单位。它们的代数张量积 $\mathcal A\odot\mathcal B$ 由有限和 $\sum_i a_i\otimes b_i$ 组成，乘法与伴随由
$$
(a\otimes b)(c\otimes d)=ac\otimes bd,\qquad
(a\otimes b)^*=a^*\otimes b^*
$$
线性或共轭线性地延拓。固定忠实含幺等距表示 $\pi_0:\mathcal A\to\mathcal B(H_0)$、$\rho_0:\mathcal B\to\mathcal B(K_0)$。由 Hilbert 空间张量积 $H_0\otimes K_0$ 上的张量算子，定义
$$
\left\|\sum_i a_i\otimes b_i\right\|_{\min}
=\left\|\sum_i\pi_0(a_i)\otimes\rho_0(b_i)\right\|.
\tag{48.1}
$$

**定理 48.1（空间范数与表示无关）。** 式 (48.1) 是 $C^*$ 范数，不依赖所选的忠实含幺等距表示。并且任意两个含幺表示 $\pi,\rho$ 的空间张量表示都满足
$$
\|(\pi\odot\rho)(z)\|\le\|z\|_{\min}.
\tag{48.2}
$$

**证明。** 空间张量作用是星同态，所以 (48.1) 满足次乘性和 $C^*$ 恒等式。要证明它是真范数，把 $z$ 写成 $\sum_i a_i\otimes b_i$，使 $b_i$ 线性无关（在有限张成的第二因子空间里选基即可）。若张量算子为零，对第一因子取任意两个向量 $\xi,\eta$ 的系数，得
$$
\sum_i\langle\xi,\pi_0(a_i)\eta\rangle\,\rho_0(b_i)=0.
$$
由 $\rho_0$ 单射和 $b_i$ 线性无关，各系数为零；对所有 $\xi,\eta$ 得 $\pi_0(a_i)=0$，由忠实性有 $z=0$。

现在设 $\pi,\rho$ 作用于 $H,K$。取 $H$ 中有限维子空间 $E$，令 $\phi(a)=i_E^*\pi(a)i_E$，其中 $i_E$ 是等距包含。这是含幺完全正映射，其每个矩阵放大都是收缩：在相应直和上先作逐块星表示再压缩，范数不会增加。对 $\rho_0$ 的空间 $K_0$ 再取有限维子空间 $F$，把 $z$ 的第二因子压缩到 $F$，得到
$$
z_F=\sum_i a_i\otimes (i_F^*\rho_0(b_i)i_F)\ \in\mathcal A\odot\mathcal B(F).
$$
选 $F$ 的正交基，将它识别成 $M_{\dim F}(\mathcal A)$ 中的元素。其范数按 $\pi_0$ 的矩阵表示，恰是原空间张量算子压缩到 $H_0\otimes F$ 的范数，不超过 $\|z\|_{\min}$。对它应用 $\phi$ 的相应矩阵放大，得 $\|(\phi\odot i_F^*\rho_0(\cdot)i_F)(z)\|\le\|z\|_{\min}$。令 $F$ 遍历有限维子空间：相应投影在 $E\otimes K_0$ 上强趋于恒等，夹乘固定有界算子的结果强趋原算子。因此 $\|(\phi\odot\rho_0)(z)\|\le\|z\|_{\min}$。

因为 $E$ 有限维，$\sum_i\phi(a_i)\otimes b_i$ 可当成 $M_{\dim E}(\mathcal B)$ 中的元素。在这个矩阵代数上，应用 $\rho$ 比用 $\rho_0$ 定义的范数不更大：$\rho$ 的逐块表示是星同态，而 $\rho_0$ 的逐块表示单射等距。因此
$$
\|(\phi\odot\rho)(z)\|\le\|(\phi\odot\rho_0)(z)\|\le\|z\|_{\min}.
$$
最后对 $E$ 也取有限维投影的强极限，就得到 (48.2)。上述强极限不需空间可分；例如 $P_E\otimes I_K$ 在有限张量和上收敛而且一致有界，所以在全空间强收敛。将 (48.2) 用于另一对忠实表示，再交换两对表示的角色，得到范数相等。

按此范数完备化得到 $\mathcal A\otimes_{\min}\mathcal B$。它是在所选 $H_0\otimes K_0$ 上的范数闭星代数，因此仍为 $C^*$ 代数。

## 48.2　所有交换实现与最大范数

**定理 48.2（交换实现的普遍性质）。** 让 $(\pi,\rho)$ 遍历所有作用在同一个 Hilbert 空间上的含幺表示对，且 $\pi(a)\rho(b)=\rho(b)\pi(a)$ 对所有 $a,b$ 成立。定义
$$
\left\|\sum_i a_i\otimes b_i\right\|_{\max}
=\sup_{\pi,\rho}\left\|\sum_i\pi(a_i)\rho(b_i)\right\|.
\tag{48.3}
$$
这是 $C^*$ 范数，满足 $\|z\|_{\min}\le\|z\|_{\max}$。完备化 $\mathcal A\otimes_{\max}\mathcal B$ 的含幺表示与这样的交换表示对一一对应，要求在 $a\otimes1$ 与 $1\otimes b$ 上分别为 $\pi(a)$、$\rho(b)$。

**证明。** 每一对交换表示通过双线性映射 $a\otimes b\mapsto\pi(a)\rho(b)$ 决定星同态，因交换性恰可将各因子的乘法和伴随归回各自位置。其范数不超过 $\sum_i\|a_i\|\|b_i\|$，所以给每个 $z$ 的上确界是有限的。在空间实现中，两个表示 $a\mapsto\pi_0(a)\otimes I$ 与 $b\mapsto I\otimes\rho_0(b)$ 交换，故最小范数是其中一个测试；这也保证 (48.3) 的非退化性。对每个表示对分别用范数三角不等式、次乘性及 $C^*$ 恒等式，取上确界可得最大范数的三条性质，最后一条使用 $\sup\|R(z)\|^2=(\sup\|R(z)\|)^2$。

已给交换表示时，代数张量上的相应表示由 (48.3) 收缩，唯一连续延拓到完备化，星同态性质由运算的连续性保留。反过来，任何完备化上的含幺表示限制在两份嵌入代数上，就是一对交换表示；有限和稠密，故它由这两份限制唯一确定。对单个简单张量，两种范数都等于 $\|a\|\|b\|$：空间范数的上界由算子范数给出，下界在简单张量单位向量上分别逼近两侧算子的范数；(48.3) 的反向上界由 $\|\pi(a)\rho(b)\|\le\|a\|\|b\|$ 给出。真正要比较的是多个简单张量的和。

例如 $H_0=K_0=\mathbb C^n$ 且 $\mathcal A=\mathcal B=M_n(\mathbb C)$，$\sum_{i,j}E_{ij}\otimes E_{ji}$ 在标准乘积基上交换两个因子，范数为一。若改成 $\sum_{i,j}E_{ij}\otimes E_{ij}$，得到与 $\Omega=\sum_i e_i\otimes e_i$ 对应的秩一算子 $\Omega\Omega^*$，范数为 $n$。不能用单项范数加总来替代这些实际范数。

## 习题

[查看本章题解](SOLUTIONS.md#第四十八章)

<div data-mb-exercise="ch48-ex01">

**练习 48.1（分清两个张量的作用）。** 对 $n\ge2$，令 $X=\sum_{i,j}E_{ij}\otimes E_{ji}$、$Y=\sum_{i,j}E_{ij}\otimes E_{ij}$。求 $X,Y$ 的平方、$\|\cdot\|_{\min}$ 范数及 $Y/n$ 的秩。再通过 $e_1\otimes e_2-e_2\otimes e_1$ 检验 $X$ 是否为正。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2（两个完备化之间的自然映射）。** 证明代数张量上的恒等映射延拓为满星同态 $\mathcal A\otimes_{\max}\mathcal B\to\mathcal A\otimes_{\min}\mathcal B$。若这个映射单射，证明两个范数在代数张量上完全相同。为什么不能只凭它具有稠密值域就直接宣称满射？

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3（改变左边的代数）。** 若 $\theta:\mathcal A\to\mathcal C$ 是含幺星同态，证明 $\theta\odot\operatorname{id}_{\mathcal B}$ 对两种范数都是收缩。若 $\theta$ 单射，再证明它对最小范数等距。提示：在两个范数的定义中分别看组合表示与拉回交换表示对。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4（两份态组成一个态）。** 设 $\varphi,\psi$ 分别是 $\mathcal A,\mathcal B$ 上的态。证明 $(\varphi\odot\psi)(\sum_i a_i\otimes b_i)=\sum_i\varphi(a_i)\psi(b_i)$ 延拓为 $\mathcal A\otimes_{\min}\mathcal B$ 上的态。要求指出为何不需要各自的 GNS 表示忠实。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5（和二点代数张量）。** 设 $\mathcal B=\mathbb C^2$，令 $q_1=(1,0)$、$q_2=(0,1)$。对任意 $a_1,a_2\in\mathcal A$，证明
$$
\|a_1\otimes q_1+a_2\otimes q_2\|_{\max}
=\|a_1\otimes q_1+a_2\otimes q_2\|_{\min}
=\max(\|a_1\|,\|a_2\|).
$$
从而把这两个张量积都识别为同一个直和代数。

</div>
