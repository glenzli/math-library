# 第二十四章　Beurling 不变子空间与外函数的循环性

例如，要求单位圆盘上的平方可积 Hardy 函数在原点具有至少二阶零点，则这一性质在乘以因子 $z$ 后仍然保持。因此闭子空间 $z^2H^2$ 对乘以 $z$ 的移位算子是不变的。然而，盘内没有零点的奇异内函数同样能生成真不变子空间，故盘内零点不足以刻画一般不变子空间。本章证明 Beurling 定理，并由有界全纯函数的规范分解刻画其多项式倍数在 Hardy 范数下的闭线性空间。

## 24.1　乘一次之后，哪些方向不能回来

令 $m$ 为圆周 $\mathbb T$ 上的归一化弧长测度。使用[第二十章的 $H^2$ 范数与边界等距映射](20_hardy_space_and_l2_boundary_values.md)，写
$$
\langle f,g\rangle=\int_{\mathbb T}f^*\overline{g^*}\,dm
=\sum_{j\ge0} f_j\overline{g_j}.
$$
这里 $f_j,g_j$ 是 Taylor 系数，内积对第一个变量线性。[第二十二章](22_herglotz_measures_and_singular_inner_functions.md)保证 $f^*$ 也是几乎处处的径向极限。令 $Sf(z)=zf(z)$；系数右移表明 $S$ 等距。若有界全纯函数 $\theta$ 满足 $|\theta^*|=1$ 几乎处处，就称 $\theta$ 是**内函数**。乘法算子 $M_\theta:f\mapsto\theta f$ 把 $H^2$ 映入自身：每个半径上的平方均值至多放大 $\|\theta\|_\infty^2$ 倍；再取边界值得 $(\theta f)^*=\theta^*f^*$，故 $M_\theta$ 等距。它的像 $\theta H^2$ 闭且 $S$ 不变。

**引理 24.1（游荡方向）。** 若闭子空间 $M\subseteq H^2$ 满足 $SM\subseteq M$，令 $W=M\ominus SM$。则 $S^jW$ 两两正交，且
$$
M=\overline{\bigoplus_{j\ge0}S^jW}.
$$
右侧先取有限正交和，再取闭包。若 $M\ne\{0\}$，则 $W\ne\{0\}$。

**证明。** 由于 $S$ 等距且 $M$ 完备，$SM$ 闭。若 $j<k$，把两个向量都去掉 $j$ 次公因子 $S$，内积化为 $\langle w,S^{k-j}v\rangle=0$，因为 $w,v\in W$ 而 $S^{k-j}v\in SM$。设 $f\in M$ 与每个 $S^jW$ 正交。先用 $j=0$ 得 $f=Sg$ 且 $g\in M$；再用 $j+1$ 得 $\langle g,S^jw\rangle=\langle f,S^{j+1}w\rangle=0$。反复应用可知 $f\in S^kM$ 对每个 $k$ 都成立。其前 $k$ 个 Taylor 系数必须全为零，故 $f=0$。因此闭正交和已是 $M$；若 $W$ 为零，$M$ 也为零。$\square$

游荡空间是 $M$ 中与移位像正交的方向所组成的子空间，其各阶正向移位彼此正交。本例中还具有纯移位性质：反复属于各阶移位像的向量只能是零向量，因而在 $H^2$ 中没有非零向量可以在该不变子空间内作任意多次的反向移位。

## 24.2　为什么游荡方向只有一个

**定理 24.2（Beurling）。** 每个非零的闭 $S$ 不变子空间都有形式 $M=\theta H^2$，其中 $\theta$ 为内函数，且除了常数相位外唯一。允许 $\theta$ 为模一常数，此时 $M=H^2$。

**证明。** 取引理 24.1 中的单位向量 $\theta\in W$，先只知它属于 $H^2$。正交关系 $\langle S^j\theta,\theta\rangle=0$ 对 $j\ge1$ 成立。把内积写成边界积分，得到 $|\theta^*|^2$ 的一侧非零 Fourier 系数全为零；因它是实函数，另一侧也为零。零阶 Fourier 系数等于 $\|\theta\|_2^2=1$。因此 $|\theta^*|^2=1$ 几乎处处：有限测度在所有三角多项式上的积分确定它在连续函数上的积分，后者唯一确定测度。Poisson 表示给出 $|\theta(z)|\le1$，所以 $\theta$ 是内函数。

若 $\psi\in W$，对每个整数 $j\ge1$，将 $\langle S^j\psi,\theta\rangle=\langle \psi,S^j\theta\rangle=0$ 写成边界积分。此时两组等式分别消掉 $\psi^*\overline{\theta^*}$ 的两个方向上的非零 Fourier 系数。这仍是可积密度，故为常数 $c$ 几乎处处。由 $|\theta^*|=1$ 得 $\psi^*=c\theta^*$，进而 $\psi=c\theta$。于是 $W=\mathbb C\theta$。把它代入引理 24.1，利用 $M_\theta$ 等距以及多项式在 $H^2$ 稠密，得 $M=\theta H^2$。若另一内函数 $\phi$ 也满足 $\phi H^2=M$，用 $H^2=\mathbb C1\oplus zH^2$ 和 $M_\phi$ 的等距性知 $M\ominus SM=\mathbb C\phi$，所以 $\phi$ 与 $\theta$ 只差一个模一常数。$\square$

例如 $M=z^2H^2$ 的游荡空间为 $\mathbb Cz^2$。一般闭不变子空间的生成元却不能仅由盘内零点确定。例如 $S_t(z)=\exp(-t(1+z)/(1-z))$ 在盘内无零点，且边界模几乎处处为一；当 $t>0$ 时，其原点值 $e^{-t}$ 表明它不是模一常数，故 $S_tH^2$ 为真闭不变子空间。

## 24.3　外函数的多项式倍数可以逼近常数

对 $f\in H^2$，记 $[f]=\overline{\{p f:p\in\mathbb C[z]\}}^{\,H^2}$。称 $f$ 为**循环向量**，若 $[f]=H^2$。等价地，仅需验证 $1\in[f]$，因为 $[f]$ 闭且 $S$ 不变。上述闭包按 $H^2$ 范数取得，不是逐点收敛的闭包，也不是整个圆盘上按一致范数的闭包。

**定理 24.3（有界外函数的循环性）。** 设非零 $f\in H^\infty$ 的[标准分解](23_bounded_hardy_canonical_factorization.md)为 $f=c\,B S_\sigma O_w$，其中 $|c|=1$，$B$ 是 Blaschke 因子，$S_\sigma$ 是奇异内因子，$w=|f^*|$。则 $[f]=B S_\sigma H^2$。特别地，$f$ 循环当且仅当其内因子为常数。

**证明。** 先对规范外函数 $O_w$。对 $0<\varepsilon\le1$，令 $w_\varepsilon=\max(w,\varepsilon)$，并用相同的外函数公式构造 $O_{w_\varepsilon}$。它的模在盘内下界为 $\varepsilon$，因为 $\log w_\varepsilon\ge\log\varepsilon$ 而 Poisson 核积分为一；故其倒数属于 $H^\infty$。令 $g_\varepsilon=O_w/O_{w_\varepsilon}$。用多项式在 $H^2$ 逼近 $1/O_{w_\varepsilon}$，再乘上有界的 $O_w$，得 $g_\varepsilon\in[O_w]$。又有
$$
\log|g_\varepsilon|=P[(\log w-\log w_\varepsilon)m]\le0,\qquad
g_\varepsilon(0)=\exp\!\left(\int_{\mathbb T}(\log w-\log w_\varepsilon)\,dm\right)\longrightarrow1.
$$
最后一个极限用支配收敛：$|\log w-\log w_\varepsilon|\le(\log w)^-$，而右侧可积。由于 $0<g_\varepsilon(0)\le1$ 且 $\|g_\varepsilon\|_2\le1$，
$$
\|g_\varepsilon-1\|_2^2
=\|g_\varepsilon\|_2^2+1-2\operatorname{Re}g_\varepsilon(0)
\le2-2g_\varepsilon(0)\longrightarrow0.
$$
所以 $1\in[O_w]$。一般 $f$ 的多项式倍数是这些倍数经等距乘法 $M_{B S_\sigma}$ 得到的（常数 $c$ 不改变线性空间）；取闭包即得公式。不变子空间的唯一性再给循环性的充要条件。$\square$

**例 24.4（倒数不有界，仍可显式逼近）。** 对 $f(z)=1-z$，取
$$
p_N(z)=\sum_{j=0}^{N-1}\left(1-\frac jN\right)z^j.
$$
将相邻次数的系数相减，得到 $(1-z)p_N=1-N^{-1}\sum_{j=1}^N z^j$，故误差范数为 $N^{-1/2}$。若改用几何级数的截断多项式 $\sum_{j=0}^{N-1}z^j$，则误差为 $z^N$，其范数恒为一。两种多项式序列虽在盘内具有相同的逐点极限，但 $H^2$ 范数收敛性不同：前者的误差以小系数分布于多个次数，后者则集中于单个次数。

原始定理见 [A. Beurling, *On two problems concerning linear transformations in Hilbert space*](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5689-11511_2006_Article_BF02395019.pdf)。本章只调用前章已经证明的 $H^\infty$ 规范分解，不以任意 $H^p$ 的因子分解作前提。

## 习题

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 对非负整数 $d$ 令 $M=z^dH^2$。求 $M\ominus SM$，并求满足首个非零 Taylor 系数是正实数的 Beurling 生成元。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 令 $\psi=(1-z)/\sqrt2$。计算 $\|\psi\|_2$ 和 $\langle S\psi,\psi\rangle$，解释为什么 $\psi$ 不能成为任意闭 $S$ 不变空间的游荡方向。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 逐项证明例 24.4 的 $(1-z)p_N$ 恒等式。若要求其 $H^2$ 误差范数不超过 $1/20$，求此族中最小的 $N$。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 对 $t>0$，令 $f=S_t(1-z)$，其中 $S_t$ 是本章的单原子奇异内函数。证明它在盘内无零，却不是循环向量；求 $[f]$，并指出对应内函数的边界模。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 对 $f=z^2(1-z)$，求 $[f]^\perp$。证明对于任意 $h\in H^2$，用多项式倍数 $p f$ 能达到的误差下确界为 $\sqrt{|h(0)|^2+|h'(0)|^2}$。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十四章)
