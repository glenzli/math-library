# 第六十章　迹平方空间的左乘与右乘为何互为交换子

迹平方完备化添入了许多原代数中没有的向量。在这个空间中，左乘与右乘显然交换；反过来，是否每个与全部右乘交换的有界算子，仍来自某个原代数元素的左乘？关键是认识怎样的完备化向量其实带有算子范数上界。本章用极分解裁剪证明这条有界向量判据，再由它恢复整个交换子。

## 60.1　两套乘法在同一个 Hilbert 空间上延拓

设 $M$ 是非零具体 von Neumann 代数，带忠实正规迹态 $\tau$。沿用[第五十八章](58_trace_preserving_expectations_in_finite_von_neumann_algebras.md)的迹平方空间 $K=L^2(M,\tau)$，把原来的单位向量记作 $\Omega=[I]$。对 $a,b,x\in M$ 定义
$$
L_a x=ax,\qquad R_b x=xb.
$$
由乘法和正序，
$$
\|a x\|_2^2=\tau(x^*a^*ax)\le\|a\|^2\|x\|_2^2,\qquad
\|xb\|_2^2=\tau(x^*x\,bb^*)\le\|b\|^2\|x\|_2^2.
$$
第二式用了迹性质和正元夹乘保序，例如 $\tau(uv)\ge0$ 对正元 $u,v$ 成立。所以两种乘法都唯一延拓为 $K$ 上的有界算子。延拓后 $L_aL_b=L_{ab}$，$R_aR_b=R_{ba}$，$L_a^*=L_{a^*}$、$R_b^*=R_{b^*}$，且 $L_aR_b=R_bL_a$；这些等式都可在稠密的 $M$ 上逐项核对。注意右乘是反表示，乘法次序反向。

由 $\|x^*\|_2=\|x\|_2$，$Jx=x^*$ 延拓成 $K$ 上的反线性等距对合（反酉算子）。它满足 $J L_a J=R_{a^*}$、$J R_a J=L_{a^*}$。左右两种作用都以 $\Omega$ 为循环向量，因为 $L_a\Omega=a$、$R_a\Omega=a$，这些向量张成稠密子空间；它也是分离向量，即若 $L_a\Omega=0$，则忠实性给 $a=0$，右乘同理。特别地 $a\mapsto L_a$ 是忠实星表示，由[第四十三章](43_corona_algebras_and_busby_extensions.md)的单射星同态等距性可知 $\|L_a\|=\|a\|$。

**命题 60.1（左表示的正规性与弱闭性）。** $a\mapsto L_a$ 是正规表示，其像 $L(M)$ 在 $\mathcal B(K)$ 中构成 von Neumann 代数。

**证明。** 对 $y,z\in M$，$a\mapsto\langle y,L_a z\rangle_2=\tau(y^*az)$ 是正规泛函，因为原迹正规且固定左右乘法超弱连续。对任意 $\xi,\eta\in K$，用 $M$ 中的向量在 $\|\cdot\|_2$ 下近似两者。由 $\|L_a\|\le\|a\|$，这些向量读数逼近在 $\|a\|\le1$ 上一致成立，所以其极限 $a\mapsto\langle\xi,L_a\eta\rangle_2$ 仍属于范数闭的预对偶 $M_*$。$K$ 上的迹类泛函可由有限秩读数作迹范数逼近，合成 $L$ 后仍在泛函范数下逼近，故每个超弱读数都经 $L$ 拉回为正规的。这证明正规性。

为证明弱闭性，取 $T\in L(M)''$，假定 $\|T\|\le1$（其他情形可缩放）。$L(M)$ 是范数闭的含幺星代数，所以[第十三章](13_kaplansky_density_and_bounded_strong_approximation.md)的 Kaplansky 稠密性给 $a_\alpha\in M$，使 $\|L_{a_\alpha}\|\le1$、$L_{a_\alpha}\to T$ 强收敛。由等距性 $\|a_\alpha\|\le1$。原代数的单位球弱算子紧，取一个子网弱算子趋于 $a\in M$；因为范数一致有界，亦超弱趋于 $a$。由已证正规性，该子网 $L_{a_\alpha}$ 超弱趋于 $L_a$，尤其弱算子趋于它。另一方面仍强趋于 $T$，故 $T=L_a$。所以 $L(M)=L(M)''$，由双交换子定理可知它弱算子闭。

## 60.2　用右乘的范数界认出原代数元素

对 $\xi\in K$，将 $R_x\xi$ 记作 $\xi x$。这仅表示对完备化向量的右作用，不预先假设 $\xi$ 本身是有界算子。

**定理 60.2（右有界向量判据）。** 若 $\xi\in K$ 及 $C\ge0$ 满足
$$
\|\xi x\|_2\le C\|x\|_2\qquad(x\in M),
\tag{60.1}
$$
则存在唯一 $a\in M$ 代表 $\xi$，且 $\|a\|\le C$。反之，任意 $a\in M$ 作为迹平方向量满足 (60.1)，可以取 $C=\|a\|$。

**证明。** 反向来自左乘范数估计，唯一性来自忠实性。若 $C=0$，在 (60.1) 取 $x=I$ 得 $\xi=0$。以下设 $C>0$。取 $b_j\in M$ 在迹平方范数下趋于 $\xi$，并对它作原代数中的极分解 $b_j=v_j|b_j|$。由[第五十二章](52_projection_lattices_supports_and_polar_decomposition.md)知 $v_j\in M$，其初投影是 $s(|b_j|)$。令
$$
d_j=(|b_j|-CI)_+,\qquad
c_j=v_j(|b_j|-d_j).
$$
由连续函数演算知 $\|c_j\|\le C$，且 $b_j-c_j=v_jd_j$。因为 $d_j$ 的支撑不超过 $v_j^*v_j$，有 $\|v_jd_j\|_2=\|d_j\|_2$。

以下将裁剪误差直接与 $\xi$ 比较。令 $d_j^{1/2}$ 右乘两侧向量，由伴随关系，
$$
\langle \xi,v_j d_j\rangle_2
=\langle \xi d_j^{1/2},v_jd_j^{1/2}\rangle_2 .
$$
用假设和 Cauchy–Schwarz，其绝对值不超过 $C\,\tau(d_j)$。而
$$
\langle b_j,v_jd_j\rangle_2
=\tau(|b_j|d_j)=C\,\tau(d_j)+\tau(d_j^2),
$$
末步逐个谱值检验：在 $d_j$ 非零时 $|b_j|=C+d_j$。相减取实部，得到
$$
\|d_j\|_2^2\le
\operatorname{Re}\langle b_j-\xi,v_jd_j\rangle_2
\le\|b_j-\xi\|_2\|d_j\|_2.
$$
$d_j=0$ 时裁剪无误差；否则除以 $\|d_j\|_2$，得
$\|b_j-c_j\|_2\le\|b_j-\xi\|_2$，
从而 $c_j\to\xi$ 于迹平方范数。

现在 $\|c_j\|\le C$，所以在原具体代数中可取弱算子收敛子网，记极限为 $a\in M$、$\|a\|\le C$。有界弱算子收敛推出超弱收敛，于是对每个 $y\in M$，$\tau(y^*a)=\lim_j\tau(y^*c_j)=\langle y,\xi\rangle_2$（第一个极限取子网）。由稠密性，$a$ 在 $K$ 中对应的向量正是 $\xi$。证明至此并未把任意迹平方向量先当作可逐点相乘的函数。

## 60.3　两套乘法恰为彼此的交换子

**推论 60.3（迹标准表示的交换子）。** 在 $K=L^2(M,\tau)$ 上，
$$
R(M)'=L(M),\qquad L(M)'=R(M).
$$

**证明。** 左右作用已知互相交换，所以 $L(M)\subseteq R(M)'$。反过来，令 $T$ 与所有 $R_x$ 交换，取 $\xi=T\Omega$。对 $x\in M$，
$$
\xi x=R_x T\Omega=T R_x\Omega=Tx,
$$
因而 $\|\xi x\|_2\le\|T\|\|x\|_2$。由定理 60.2，$\xi$ 来自某个 $a\in M$，$\|a\|\le\|T\|$。于是 $Tx=ax=L_a x$ 对稠密的 $M$ 中每个 $x$ 成立，故 $T=L_a$。把已经证明的等式用反酉对合 $J$ 共轭，因 $JL_aJ=R_{a^*}$ 且 $JR_aJ=L_{a^*}$，即得到 第二个交换子等式。这说明左右作用不是碰巧构成两个互相交换的子代数，而是彼此已经没有可继续加入的交换算子。

## 习题

[查看本章题解](SOLUTIONS.md#第六十章)

<div data-mb-exercise="ch60-ex01">

**练习 60.1（矩阵代数的标准表示）。** 在 $M=M_n(\mathbb C)$ 取归一化迹。证明 $K$ 的正交标准基可取 $\sqrt n E_{ij}$，并用 $e_i\otimes e_j$ 识别为 $\mathbb C^n\otimes\mathbb C^n$。在该识别中求 $L_a,R_b$ 的矩阵表达式。

</div>

<div data-mb-exercise="ch60-ex02">

**练习 60.2（群因子的迹平方空间）。** 对 $M=L(G)$ 和第五十六章的正则迹，证明映射 $x\mapsto x\delta_e$ 延拓为从 $K$ 到 $\ell^2(G)$ 的酉算子，并求左乘 $\lambda_g$ 与右乘 $\lambda_g$ 在后者上的作用。

</div>

<div data-mb-exercise="ch60-ex03">

**练习 60.3（加权序列中的有界向量边界）。** 令 $M=\ell^\infty(\mathbb N)$，$\tau(x)=\sum_{j\ge1}2^{-j}x_j$。刻画 $L^2(M,\tau)$，证明 (60.1) 当且仅当 $\sup_j|\xi_j|\le C$。举一个迹平方可和却不是右有界向量的例子。

</div>

<div data-mb-exercise="ch60-ex04">

**练习 60.4（直接由支撑投影检测左乘范数）。** 给 $a\ne0$ 和 $0<t<\|a\|$，令 $p=s((|a|-tI)_+)$。证明 $p\ne0$，并使用 $p/\|p\|_2$ 给左乘算子 $L_a$ 的范数下界。不使用单射星同态等距性的定理。

</div>

<div data-mb-exercise="ch60-ex05">

**练习 60.5（同时是左乘和右乘的算子）。** 证明 $L(M)\cap R(M)=L(Z(M))$。若 $M$ 是因子，说明这个交空间只有什么算子。

</div>
