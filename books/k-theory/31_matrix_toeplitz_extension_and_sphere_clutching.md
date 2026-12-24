# 第三十一章　矩阵 Toeplitz 指数怎样记住赤道拼接

同一个圆周矩阵可以参与两种看似无关的操作：在赤道上把两个半球中的纤维接起来，或者沿圆周乘到一个向量值 Fourier 级数上，再删掉负次数。前一种操作得到向量丛，后一种得到算子；前一章中常数项的那一点缺失，在这里恰好读出一个球面虚丛的坐标。再把所有紧误差视为不可见，就能说明为什么有的符号始终不能被提升成可逆算子。

## 31.1 矩阵的核方向也能被局部放大

设 $G:S^1\to M_s(\mathbb C)$ 连续，把 $P$ 按分量作用在 $H^2\otimes\mathbb C^s$ 上，仍记压缩为 $T_G$。乘积公式逐项成立，$T_GT_H-T_{GH}$ 仍紧：只要 $H$ 是矩阵三角多项式，落入负次数的所有分量位于同一有限维频带内，再取一致逼近即可。

若 $G$ 处处可逆，$T_{G^{-1}}$ 是模紧算子的逆。反过来，若 $G(\zeta)$ 奇异，选单位向量 $v\in\ker G(\zeta)$。前一章的 (30.2) 适用于 $k_{r,\zeta}v$，得到一列弱趋零的单位近似核向量，和 Fredholm 性矛盾。

**定理 31.1（矩阵 Toeplitz 指数）。** $T_G$ 是 Fredholm 当且仅当 $\det G$ 在 $S^1$ 上无零点。若此条件满足，
$$
\operatorname{ind}T_G=-\operatorname{wind}(\det G).
\tag{31.1}
$$

**证明。** 只需计算指数。设 $d=\operatorname{wind}(\det G)$。由[赤道矩阵闭路的分类](13_complex_sphere_clutching_and_k_ring.md)，$G$ 在可逆符号中同伦于 $\operatorname{diag}(z^d,1,\ldots,1)$。压缩后的同伦连续且始终 Fredholm；终点只是 $T_{z^d}$ 与若干恒等算子的直和，其指数便是 (31.1)。

若 $E_G$ 是用 $G$ 作赤道拼接的秩 $s$ 球面丛，沿第十三章的定向约定，设 $\beta=[L_1]-[\varepsilon^1]$。那么
$$
[E_G]-[\varepsilon^s]=d\,\beta
=-\operatorname{ind}(T_G)\,\beta .
\tag{31.2}
$$
这是两个模型比较的具体公式，负号来自 $T_z$ 缺少的是值域中的常数项，而不是在定义域里多出一个核向量。若反转赤道参数，$d$ 取反；不宜在未交代拼接约定时直接把某个符号称为正生成元。

## 31.2 模去紧误差之后，符号被唯一确定

令 $\mathcal H=H^2$，$\mathcal K$ 为其紧算子，取
$$
\mathcal T=\{T_f+K:f\in C(S^1),\ K\in\mathcal K\}.
$$
这集合对加法、乘积、伴随封闭。还有更强的范数公式：
$$
\inf_{K\in\mathcal K}\|T_f+K\|=\|f\|_\infty.
\tag{31.3}
$$
上界可取 $K=0$。对下界，紧算子把单位弱零列 $k_{r,\zeta}$ 送到范数趋零的列；再用 (30.2)，得到 $\|T_f+K\|\ge |f(\zeta)|$，遍历 $\zeta$ 即可。故如果 $T_f+K=T_g+L$，则 $f=g$；若一列 $T_{f_j}+K_j$ 在范数下 Cauchy，由 (31.3) 得 $f_j$ 一致 Cauchy，于是 $T_{f_j}$ 与 $K_j$ 也分别收敛。因此 $\mathcal T$ 是含恒等元的 $C^*$ 代数，并有短正合列
$$
0\longrightarrow\mathcal K\longrightarrow\mathcal T
 \xrightarrow{\ \sigma\ } C(S^1)\longrightarrow0,
\qquad \sigma(T_f+K)=f .
\tag{31.4}
$$
所谓正合在这里就是说：符号映射满射，恰好把紧算子送到零，并且保持乘法与伴随。矩阵版本按块成立。

## 31.3 可逆提升的障碍恰是指数

**命题 31.2。** 对连续可逆矩阵符号 $G$，存在一个真正可逆的提升 $T_G+K$（$K$ 为紧算子），当且仅当 $\operatorname{wind}(\det G)=0$。此时可取 $K$ 为有限秩。

**证明。** 紧扰动保指数，可逆算子指数为零，故零绕数是必要条件。若绕数为零，Fredholm 算子 $T_G$ 的核与值域补同维。选一个从核到值域补的线性同构，并在核的正交补上延拓为零，得到有限秩算子 $K$。在核的补上原算子已经同构到其闭值域，附加的 $K$ 恰好补出另一块，所以 $T_G+K$ 可逆。

特别地，(31.4) 没有保持单位的 $*$ 同态截面。若有，圆周函数 $z$ 就应提升为酉算子；但任何这样的提升都和 $T_z$ 相差紧算子，指数必为 $-1$。这并不否认线性截面 $f\mapsto T_f$ 的存在；真正失败的是既保单位与乘法又保伴随的截面。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 取 $G(z)=\begin{pmatrix}z^2&1\\0&z^{-1}\end{pmatrix}$。给出拼接丛的虚类和 $T_G$ 的指数，再直接求 $T_G$ 的核与余核。将右上角改成零后，分别比较两个维数。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 设 $G(z)=\begin{pmatrix}1&z\\z^{-1}&1\end{pmatrix}$。不用 (31.1)，直接给出其压缩算子的一族无限维核向量，并判断余核。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 将 $G$ 改为 $G_m(z)=G(z^m)$，其中 $m\in\mathbb Z$ 且 $G$ 处处可逆。分别计算对应指数和对应球面虚丛的系数，解释 $m=0$ 与 $m=-1$ 的情形。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 推广 (31.3)：证明 $\inf_K\|T_G+K\|=\sup_{\zeta\in S^1}\|G(\zeta)\|_{\mathrm{op}}$，其中 $G$ 不必处处可逆，$K$ 在向量值 Hardy 空间上取遍紧算子。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 对 $G=\operatorname{diag}(z,z^{-1})$，$T_G$ 本身不可逆。构造一个秩一扰动使它变成酉算子，并直接检查保持范数和满射性。

</div>
