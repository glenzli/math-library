# 第十一章　留数对偶与 Riemann–Roch 定理

给定亚纯函数的允许极点阶数时，Laurent 主部系数受到全纯微分的留数配对约束。本章计算这些约束的独立个数，再通过局部 Taylor 系数与微分主部的配对处理规定的零点，利用主部可解性判据和有限维线性代数证明 Riemann–Roch 公式。

## 11.1 有效除子的函数空间

记 $X$ 为紧连通亏格为 $g$ 的黎曼曲面。对整除子 $D=\sum_p D(p)[p]$，记次数 $\deg D=\sum_p D(p)$。定义
$$
\begin{aligned}
\mathcal L(D)&=\{f\text{ 亚纯函数}:\operatorname{ord}_p f\ge-D(p)\ \text{对所有 }p\},\\
\mathcal I(D)&=\{\omega\text{ 亚纯一微分}:\operatorname{ord}_p\omega\ge D(p)\ \text{对所有 }p\}.
\end{aligned}
\tag{11.1}
$$
在各空间都包含零元。分别写 $\ell(D)=\dim_{\mathbb C}\mathcal L(D)$、$i(D)=\dim_{\mathbb C}\mathcal I(D)$。记 $\Omega=\mathcal I(0)$ 为全纯一微分空间，其维数为 $g$（定理 9.3）。若 $D(p)>0$，在 $p$ 给函数极点预算，却要求微分至少消失该阶；若 $D(p)<0$，两种要求正好反过来。

先设 $A$ 为有效除子，即所有 $A(p)\ge0$。记 $P_A$ 为各支撑点上允许阶数不超过 $A(p)$ 的**函数主部空间**的直和，因每点有 $A(p)$ 个负幂位置，其总维数是 $\deg A$。定义
$$
R_A:P_A\longrightarrow\Omega^*,\qquad
R_A(P)(\omega)=\sum_p\operatorname{Res}_p(P_p\omega).
\tag{11.2}
$$
按定理 10.2，$\mathcal L(A)$ 取主部的像恰为 $\ker R_A$，主部为零的函数恰是常数。另一方面，$R_A$ 的对偶映射 $\Omega\to P_A^*$ 的核恰为 $\mathcal I(A)$：在点 $p$，用 $z_p^{-j}$ 单独作测试，留数读出的就是微分系数中 $z_p^{j-1}$ 项；所有 $1\le j\le A(p)$ 都为零，正表示微分在该点至少消失 $A(p)$ 阶。因此 $R_A$ 的秩等于 $g-i(A)$，进而
$$
\ell(A)=1+\deg A-\bigl(g-i(A)\bigr).
\tag{11.3}
$$
这份证明同时给出 $\mathcal L(A)$ 的有限维性，且允许 $A=0$（此时 $P_A=0$，右边为 $1$）。

比如固定一个点 $p$，取 $m>g$，由式 (11.3) 有 $\ell(m[p])\ge1+m-g>1$。因此每张紧连通黎曼曲面都有非恒定的亚纯函数，也就有到球面的非恒定全纯映射。这里得到存在性，才可在任意紧曲面上无条件使用第六章推论 6.7 的典范次数公式。

## 11.2 局部截断函数与微分主部的留数配对

若 $B$ 为有效除子，记 $J_B^{\rm fun}$ 为在每个支撑点 $p$ 取全纯函数芽模 $z_p^{B(p)}$ 的直和，也就是记下各点的前 $B(p)$ 个 Taylor 系数。它与**微分主部空间** $Q_B$ 有完美配对
$$
J_B^{\rm fun}\times Q_B\longrightarrow \mathbb C,\qquad
(j,Q)\longmapsto\sum_p\operatorname{Res}_p(j_p Q_p).
\tag{11.4}
$$
用任一代表计算皆相同：函数代表相差消失至少 $B(p)$ 阶的项，而微分主部至多有 $B(p)$ 阶极点，乘积相差的项全纯。非退化性可以直接从坐标读出：$z_p^k$ 与 $z_p^{-k-1}\,\mathrm dz_p$ 配对为 $1$，与其他基项配对为零。两边维数都是 $\deg B$，所以它们互为线性对偶。这里的乘积留数不需要坐标选择，坐标基只为证明它读尽了系数。

同样，记 $J_A^{\rm dif}$ 为全纯一微分芽在各点模掉消失至少 $A(p)$ 阶的项的直和。由相同的基配对，$J_A^{\rm dif}$ 与函数主部空间 $P_A$ 互为线性对偶。可把这条结论读成一句定位规则：**Taylor 位 $k$ 正好与 Laurent 位 $-k-1$ 配对。**

## 11.3 任意除子的对偶维数公式

把任意除子写作 $D=A-B$，其中 $A,B$ 有效且支撑不交。函数 $f\in\mathcal L(A)$ 在 $B$ 的所有点全纯，可以取出这些点的截断 Taylor 系数，给一张线性映射
$$
E_B:\mathcal L(A)\longrightarrow J_B^{\rm fun}.
$$
其核恰为 $\mathcal L(D)$，因为要求在 $B$ 指定的系数全部为零，就是要求这些点至少消失对应阶数。令 $W_B\subset Q_B$ 为 $E_B$ 的像在式 (11.4) 下的**零化空间**，即与像中每个元素配对都为零的微分主部。于是
$$
\dim W_B=\deg B-\bigl(\ell(A)-\ell(D)\bigr).
\tag{11.5}
$$

**引理 11.1（未能独立施加的零点条件有微分作证）。** 在 $B$ 的各点取主部，给满射 $\mathcal I(D)\to W_B$，核为 $\mathcal I(A)$。

**证明。** 若 $\omega\in\mathcal I(D)$，则在 $A$ 的点消失至少 $A(p)$ 阶，所以对任意 $f\in\mathcal L(A)$，$f\omega$ 在那里无极点。它在其他点也只有 $B$ 的支撑处可能有极点；由总留数为零，$\omega$ 在 $B$ 的主部与 $E_B(f)$ 配对为零。故取主部的确落在 $W_B$。取主部为零意味着 $\omega$ 在 $B$ 也无极点，剩余条件就是 $\omega\in\mathcal I(A)$，故已识别其核。

现在取任意 $Q\in W_B$。因为 $1\in\mathcal L(A)$，同常数 $1$ 的截断数据配对为零，说明 $Q$ 的总留数为零。用定理 10.4，先取一份具有这些主部、在 $B$ 外全纯的亚纯微分 $\omega_0$。它尚未必在 $A$ 处消失够多。我们要判断能否从 $\omega_0$ 中减去一份全纯微分，消去它在 $J_A^{\rm dif}$ 的数据 $j_A(\omega_0)$。

在配对 $J_A^{\rm dif}\times P_A$ 下，全纯微分截断数据的像所零化的主部，恰是能由 $\mathcal L(A)$ 里某个函数实现的主部；这就是定理 10.2 的 (10.3)。对其中任意主部 $P$，取一个实现它的 $f$。乘积 $f\omega_0$ 在 $A$ 的留数之和，是 $j_A(\omega_0)$ 与 $P$ 的配对；在 $B$ 的留数之和，是 $E_B(f)$ 与 $Q$ 的配对，后者因 $Q\in W_B$ 为零。没有其他极点，紧曲面留数定理遂给 $j_A(\omega_0)$ 与 $P$ 的配对也为零。所以 $j_A(\omega_0)$ 零化了**全纯截断数据所零化的全部主部**。在有限维完美配对中，对一个子空间取两次零化就回到原子空间（包含由定义给出，维数由秩相等给出）。故 $j_A(\omega_0)$ 本身就是某条全纯微分 $\omega_1$ 的截断数据。$\omega_0-\omega_1$ 在 $A$ 消失够多，又在 $B$ 保留 $Q$，证明满射。

**定理 11.2（紧黎曼曲面的 Riemann–Roch）。** 对任意整除子 $D$，
$$
\ell(D)-i(D)=\deg D+1-g.
\tag{11.6}
$$
若 $K$ 是一份典范除子，可将 $i(D)$ 写成 $\ell(K-D)$。

**证明。** $\mathcal L(D)\subset\mathcal L(A)$，已知有限维；引理 11.1 又把 $\mathcal I(D)$ 写成核与像均有限维的空间，故也有限维。由引理和 (11.5)，
$$
i(D)-i(A)=\dim W_B=\deg B-\ell(A)+\ell(D).
$$
移项得 $\ell(D)-i(D)=\ell(A)-i(A)-\deg B$，再用 (11.3) 就是 (11.6)。取一份非零亚纯微分 $\theta$（例如取非恒定亚纯函数的微分），令 $K=\operatorname{div}\theta$。任一亚纯微分都唯一写成 $f\theta$，其在每点的阶为 $K(p)+\operatorname{ord}_p f$。代入 (11.1) 即识别 $\mathcal I(D)$ 与 $\mathcal L(K-D)$。这也让典范次数可以从公式反读：$\ell(K)=g,\ \ell(0)=1$，在 $D=K$ 代入得 $g-1=\deg K+1-g$，即 $\deg K=2g-2$，与上述分歧计算相符。

## 11.4 负次数与高次数除子的维数

非零亚纯函数的除子次数为零（第四章）。所以当 $\deg D<0$，不可能有非零函数满足 $\operatorname{div} f+D\ge0$；此时 $\ell(D)=0$。当 $\deg D>2g-2$，$\deg(K-D)<0$，对偶项 $i(D)$ 为零，得到
$$
\ell(D)=\deg D+1-g
\qquad(\deg D>2g-2).
\tag{11.7}
$$
次数较小的场合不能直接套 (11.7)，应保留微分维数；同次数的两个除子未必施加相同数目的独立条件。

**例题 11.3（复环面上单个极点的阶数）。** 在一个复环面上固定 $p$，给极点预算 $m[p]$，$m\ge1$。此时 $g=1$、$\deg(m[p])>0=2g-2$，所以 $\ell(m[p])=m$。当 $m=1$ 时，只允许常数，故单个简单极点不可能。对任意 $m\ge2$，$\ell(m[p])-\ell((m-1)[p])=1$，故有函数真正用到 $m$ 阶极点，不只是「极点不超过 $m$ 阶」。与例题 10.3 的二阶主部计算一致。

可对照 [Donaldson, *Riemann Surfaces*, §8](https://doi.org/10.1093/acprof:oso/9780198526391.003.0008) 的结构性论证。本章在 $A,B$ 上逐个展示了局部配对，尤其说明了负系数为什么不能当作直接扣掉同样数目的独立条件。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 在球面上取 $D=3[\infty]-[0]-[1]$。求 $\ell(D)$ 与 $i(D)$，再直接写出 $\mathcal L(D)$ 的一组基作独立核对。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 在复环面上取不同点 $p,q$，令 $D=2[p]-[q]$。算 $\ell(D)$，并由一个在 $p$ 真正具有二阶极点的函数构造 $\mathcal L(D)$ 的非零元。为什么该构造不会把极点阶数从二降为一？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 设 $\deg D\ge2g$，任取一点 $p$。证明有函数 $f\in\mathcal L(D)$ 其在 $p$ 的阶恰为 $-D(p)$，而不是被迫再消失一阶（或少用一阶极点预算）。$D(p)$ 为负时结论应怎样读？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 设 $\deg D\ge2g+1$，任取点 $p$ 并取坐标 $z$。证明对 $f\in\mathcal L(D)$，可以任意指定 $z^{D(p)}f$ 的常数项和一次项。再证明对两个不同点 $p,q$，可分别任意指定 $z_p^{D(p)}f$ 与 $z_q^{D(q)}f$ 的常数项。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 当 $\deg D=0$，证明 $\ell(D)=1$ 当且仅当 $D$ 是某个亚纯函数的除子，否则 $\ell(D)=0$。分别求这两种情况下的 $i(D)$。

</div>
