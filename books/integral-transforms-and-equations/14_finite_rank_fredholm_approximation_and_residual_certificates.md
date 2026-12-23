# 第十四章　把 Fredholm 核换成一张矩阵后，怎样核实误差

第三章用 Fredholm 二择一定理说明何时有解。实际算题时，往往先把连续核换成有限秩核，再解一个矩阵方程。但矩阵有解，不能自动保证原积分方程有解；尤其靠近共振时，小的核误差可能被大幅放大。本章把有限秩构造和可逆性证书分开：先量核换了多少，再量近似方程的逆能放大多少，最后用连续方程的残差给出真正的误差上界。

## 14.1 插值只在输出变量中做

设 $X=C([a,b];\mathbb C)$，用一致范数，$Kf(x)=\int_a^b k(x,y)f(y)\,dy$，其中 $k$ 连续。我们要求解 $(I-\lambda K)f=g$。取网格 $a=x_0<\cdots<x_N=b$，最大网格宽为 $h$，$\phi_j$ 是对应的分片线性插值基函数，在节点处取 Kronecker 值。令
$$
k_h(x,y)=\sum_{j=0}^N\phi_j(x)k(x_j,y),\qquad
\omega_x(h)=\sup_{\substack{|x-x'|\le h\\x,x',y\in[a,b]}}
                       |k(x,y)-k(x',y)|.
$$

**一致核误差给算子误差。** 有 $\|K-K_h\|_{X\to X}\le (b-a)\omega_x(h)$ 且 $K_h$ 的秩至多为 $N+1$。

**证明。** 固定 $x$，非零插值权重只来自含 $x$ 的区间两端，它们非负、和为一，且离 $x$ 至多为 $h$。故 $|k(x,y)-k_h(x,y)|\le\omega_x(h)$ 对所有 $x,y$ 成立。乘 $f(y)$、积分并取上确界得算子界。另一方面输出始终在 $\{\phi_j\}$ 的线性包里，给出秩界。由一致连续性，$\omega_x(h)\to0$。

## 14.2 大算子的逆只需解一个小矩阵

不限于插值形式，设 $K_h=UV$，其中 $U:\mathbb C^m\to X$、$V:X\to\mathbb C^m$ 都有界，记 $B=VU$。插值例中，$U$ 合成基函数，$V$ 的第 $j$ 个分量是积分 $\int_a^b k(x_j,y)f(y)\,dy$。

**矩阵逆公式。** $I-\lambda UV$ 可逆当且仅当 $I_m-\lambda B$ 可逆，此时
$$
R_h=(I-\lambda UV)^{-1}=I+\lambda U(I_m-\lambda B)^{-1}V.
\tag{14.1}
$$

**证明。** 若矩阵可逆，令 $c=(I_m-\lambda B)^{-1}Vg$ 并取 $f=g+\lambda Uc$，即可算出 $Vf=c$，所以 $(I-\lambda UV)f=g$。任意解的 $Vf$ 都满足同一个矩阵方程，故解唯一，这也给出逆的公式。反之若矩阵不可逆，取 $c\ne0$ 满足 $c=\lambda VUc$，则 $Uc\ne0$，且 $(I-\lambda UV)Uc=0$，证明了反向。此处无需 $U,V$ 本身可逆或注入。

## 14.3 哪个数字真正控制误差

**事后证书。** 假设 $I-\lambda K_h$ 可逆，有 $\|R_h\|\le M_h$ 和 $\|K-K_h\|\le\varepsilon_h$。若
$$
q=|\lambda|M_h\varepsilon_h<1,
$$
则原方程唯一可解，而且
$$
\|(I-\lambda K)^{-1}\|\le\frac{M_h}{1-q},\qquad
\|f-f_h\|\le\frac{q}{1-q}\|f_h\|,\quad f_h=R_hg.
\tag{14.2}
$$
对任何候选 $\tilde f$，令连续残差 $r=g-(I-\lambda K)\tilde f$，还有
$$
\|f-\tilde f\|\le\frac{M_h}{1-q}\|r\|.
\tag{14.3}
$$

**证明。** 左因子分解为
$$
I-\lambda K=(I-\lambda K_h)\,[I-\lambda R_h(K-K_h)] .
$$
第二因子形如 $I-E_h$，其中 $\|E_h\|\le q<1$，Neumann 级数给逆及范数界 $1/(1-q)$。所以 $f=(I-E_h)^{-1}f_h$，而 $(I-E_h)^{-1}-I=(I-E_h)^{-1}E_h$，得 (14.2)。残差关系 $(I-\lambda K)(f-\tilde f)=r$ 则给 (14.3)。

若原算子已经可逆，反过来将原算子作为分解中的已知因子，就得到当 $|\lambda|\|(I-\lambda K)^{-1}\|\varepsilon_h<1$ 时近似算子也可逆。同一 Neumann 估计还给 $\|R_h\|\le\|(I-\lambda K)^{-1}\|/(1-|\lambda|\|(I-\lambda K)^{-1}\|\varepsilon_h)$。因此对固定非共振参数，近似逆的实际范数保持有界，证书的乘积可以随核误差一同趋零。若证书暂时没有通过，结论只是这个上界不够强，不是原算子已经奇异。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 在 $[0,1]$ 取 $k(x,y)=xy$ 与 $g=1$。令 $\lambda=1$，用一阶矩阵计算唯一解。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在 $[0,1]$ 取 $k(x,y)=x^2y$，用均匀步长 $h$ 在 $x$ 上线性插值。证明算子范数误差恰为 $h^2/8$。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 上题只用端点插值。取 $\lambda=1,g=1$，计算 $M_h=\|R_h\|$、证书中的 $q$、真解及近似解，并比较真误差与 (14.2) 的上界。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 在一维标量情形说明：如果已知误差只保证 $q\le1$，不能将定理的「可逆」结论推广到等号。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 在 $[0,1]$ 令 $U(c_1,c_2)=(c_1+c_2)\mathbf1$、$Vf=(\int_0^1 f,\int_0^1 yf(y)\,dy)$。求 $B$ 的非零特征值，确定逆存在的 $\lambda$，并在 $\lambda=1/2$、$g(x)=2x$ 时求解。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
