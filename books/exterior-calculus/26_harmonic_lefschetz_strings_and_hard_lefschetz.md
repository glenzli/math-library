# 第二十六章　为什么乘一幂 Kähler 类能跨过中间次数

在两份射影直线的乘积上，两条独立的二次类中，只有一个方向来自 Kähler 类本身，另一个方向一乘 Kähler 类就消失。如果复维数更高，一个类可能连续乘好几次才消失；从哪个次数开始、什么时候停下，并不是凭 Betti 数就能确定的。本章把楔乘和它的伴随一起限制到调和形式上，再用一个明确的范数递推将每种方向整理成串。硬 Lefschetz 同构及原始类的描述，都是这些串两端对称的结果。

## 26.1　局部交换子保留到调和空间

设 $X$ 是无边界的紧 Kähler 流形，复维数 $n$，Kähler 形式为 $\omega$。记 $L\alpha=\omega\wedge\alpha$，$\Lambda=L^*$。令 $H$ 在总次数 $k$ 的形式上乘 $n-k$。与外微分相关的伴随仍用[第二十四章](24_kahler_identities_and_hodge_bidegrees.md)的约定。

**命题 26.1（次数算子与调和交换）。** 有
$$
[\Lambda,L]=H,\qquad [H,L]=-2L,\qquad [H,\Lambda]=2\Lambda.
\tag{26.1}
$$
此外，$L,\Lambda$ 与 $\Delta_d$ 交换，所以都能作用于调和形式。

**证明。** 在一点取实正交的一对对余标架 $e_j,f_j$，使 $\omega=\sum_{j=1}^n e_j\wedge f_j$。把 $L$ 写成各对二维面积形式的楔乘之和 $L_j$，相应伴随为 $\Lambda_j$。不同坐标对的这些偶次算子互相交换，因此 $[\Lambda,L]=\sum_j[\Lambda_j,L_j]$。一条基单项式在第 $j$ 对占用 $0,1,2$ 个坐标时，$[\Lambda_j,L_j]$ 分别乘 $1,0,-1$：第一种是先加满再删去，第二种两边均为零，第三种只能先删再加。这三个值可以写成一减去占用数，求和即 $n-k$。另外两条式子直接由 $L,\Lambda$ 分别升降二次得到。

$L$ 与 $\partial$、$\bar\partial$ 均交换，因为 $\omega$ 为闭的 $(1,1)$ 形式。对 $[\Lambda,\partial]=i\bar\partial^*$ 取伴随得 $[L,\partial^*]=i\bar\partial$。于是
$$
[L,\Delta_\partial]=
i(\partial\bar\partial+\bar\partial\partial)=0.
$$
第二十四章已证 $\Delta_d=2\Delta_\partial$，故 $L$ 与 $\Delta_d$ 交换；再取伴随得到 $\Lambda$ 也交换。$\square$

## 26.2　从范数递推得出一整串非零项

用 $\mathcal H^k$ 表示 $k$ 次调和形式空间。称 $P^k=\ker(\Lambda:\mathcal H^k\to\mathcal H^{k-2})$ 的元素为**原始调和形式**。对一个 $\alpha\in P^k$，按 (26.1) 将 $\Lambda$ 穿过 $j$ 个 $L$，可得
$$
\Lambda L^j\alpha
=j(n-k-j+1)L^{j-1}\alpha,\qquad j\ge1 .
\tag{26.2}
$$
例如从 $j$ 到 $j+1$，第一项 $L\Lambda L^j\alpha$ 给旧系数 $j(n-k-j+1)$，交换子项 $H L^j\alpha$ 给 $n-k-2j$，相加恰得新系数。取内积，算得
$$
\|L^j\alpha\|^2=j(n-k-j+1)\|L^{j-1}\alpha\|^2 .
\tag{26.3}
$$
当 $k>n$ 时取 $j=1$，若 $\alpha\ne0$ 右端便为负，因此不存在这类原始形式。当 $k\le n$ 且 $\alpha\ne0$，式 (26.3) 先给 $L^j\alpha\ne0$ 对 $0\le j\le n-k$ 成立，再给 $L^{n-k+1}\alpha=0$。所以从 $\alpha$ 出发的整串恰好从 $k$ 次走到 $2n-k$ 次。

**定理 26.2（原始分解和硬 Lefschetz）。** 全体调和形式按原始串正交分解；对任意总次数 $k$，可写为
$$
\mathcal H^k=\bigoplus_{\substack{j\ge0,\ 0\le k-2j\le n\\ j\le n-(k-2j)}} L^j P^{k-2j}.
\tag{26.4}
$$
对 $0\le k\le n$，楔乘给出同构
$$
L^{n-k}:H^k_{\mathrm{dR}}(X;\mathbb C)
 \xrightarrow{\ \sim\ } H^{2n-k}_{\mathrm{dR}}(X;\mathbb C).
\tag{26.5}
$$
若限制到双次数 $(p,q)$、$p+q=k$，它送至 $(n-q,n-p)$ 的 Hodge 分量，并仍为同构。对 $k\le n$，原始空间也可写为 $P^k=\ker L^{n-k+1}$，右边在 $\mathcal H^k$ 上取核。

**证明。** 若总调和空间非零，在其中选一个最低次数的非零向量 $\alpha$，它必被 $\Lambda$ 消去。其串由 (26.2) 同时对 $L,\Lambda$ 不变；两者互为伴随，故串的正交补也不变，且仍按次数分解。由于调和空间有限维，重复在这个正交补中取最低次数，便分解成有限多个正交的串。每个串只有第一项会被 $\Lambda$ 消去，因此把同最低次数的各串并在一起，就给出 (26.4) 的 $P^k$ 与它们的迭代像。

每一串关于中间次数 $n$ 对称，若它含 $k$ 次项，就含 $2n-k$ 次项；$L^{n-k}$ 将前者送到后者且不变为零。因此它在全体调和空间上是同构。Hodge 定理将其识别为乘 $[\omega]^{n-k}$ 的上同调映射，因为 $L$ 从调和形式到调和形式，并对闭形式是按定义楔乘。$L$ 每次使双次数两项各加一，故 (26.5) 把不同源双次数送到不同目标双次数，并给出各自的同构。最后，(26.4) 中 $j=0$ 的原始项都被 $L^{n-k+1}$ 杀掉。若 $j\ge1$，该项的串最低次数为 $k-2j$；再乘以后处于第 $j+n-k+1$ 步，没有超过串的末步 $n-k+2j$。因此这一项的像非零，不同串的像又不能抵消。这证毕核的描述。$\square$

**例 26.3。** 在 $\mathbb{CP}^1\times\mathbb{CP}^1$ 上，令 $a,b$ 为两因子的面积类，取 Kähler 类 $a+b$。由于 $a^2=b^2=0$ 而 $ab\ne0$，两个二次方向可写成 $a+b$ 与 $a-b$。前者是从零次单位乘 $L$ 得到的一段，仍能再乘一次；后者被 $L$ 杀死，是一条只有中间次数的原始串。下一章用这个分解解释二次交叉型为何不正定。一般硬 Lefschetz 定理可对照 [Joyce, Kähler geometry 讲义 5](https://people.maths.ox.ac.uk/~joyce/Nairobi2019/KG5%2B6handout.pdf#page=11)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 在复维数三的 Hermitian 向量空间上，写 $\omega_j=e_j\wedge f_j$，取 $\alpha=\omega_1-\omega_2$。直接计算 $\Lambda\alpha,L\alpha,L^2\alpha$，并核对 $\|\alpha\|$ 与 $\|L\alpha\|$ 的比值符合 (26.3)。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 若 $p+q\le n$，证明原始 $(p,q)$ 调和空间的维数为 $h^{p,q}-h^{p-1,q-1}$，遇到负指标时后一项取零。证明不能直接把这一差值公式沿用到 $p+q>n$。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 对复维数三的平直复环面，计算 $P^0,P^1,P^2,P^3$ 的复维数。分别写出 $\mathcal H^4,\mathcal H^5,\mathcal H^6$ 由哪些原始串分量组成。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 在 $(\mathbb{CP}^1)^3$ 上令 $a,b,c$ 为各因子的面积类，取 Kähler 类 $a+2b+3c$。给出从二次到四次的 $L$ 矩阵，并用原始核的描述写出原始二次类的方程。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 设 $\alpha$ 为 $k$ 次原始形式，写出 $\|L^j\alpha\|^2/\|\alpha\|^2$ 的闭式（$\alpha\ne0$，$0\le j\le n-k$）。在 (26.4) 的每条相邻分量上计算 (26.5) 的逆应当是 $\Lambda^{n-k}$ 乘哪个系数。

</div>
