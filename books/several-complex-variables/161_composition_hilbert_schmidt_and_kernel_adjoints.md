# 第一百六十一章　复合算子、核伴随与 Hilbert–Schmidt 判据

上一章通过像测度确定了加权复合规则何时产生有界或紧算子，但是这一描述并没有给出算子的定量大小和奇异值。在研究卷积、复合与投影时，有两种特别有用的做法：一是把伴随算子作用在再生核上，这可以消除一般函数组成的无限维未知量；二是把核对角线看成全纯函数正交基的平方和，从而计算 Hilbert–Schmidt 范数。最后我们将这些判据应用于可完全对角化的球内线性收缩，以检验不同概念之间的界线。

## 161.1　再生核上的伴随

仍设 $\varphi:\mathbb B^n\to\mathbb B^n$、$h$ 全纯，$W=W_{h,\varphi}:A^2_\alpha\to A^2_\beta$ 已经有界。两个 Hilbert 空间的内积均采用对第一变量线性约定。分别记未归一化的核向量和归一化向量为

$$
 K^\gamma_z=K_\gamma(\,\cdot\,,z),\qquad
 k^\gamma_z=K^\gamma_z/\sqrt{K_\gamma(z,z)},
 \qquad\gamma=\alpha,\beta.
$$

对任意 $f\in A^2_\alpha$，再生性给

$$
 \langle f,W^*K^\beta_z\rangle_\alpha
 =\langle Wf,K^\beta_z\rangle_\beta
 =h(z)f(\varphi(z))
 =\langle f,\overline{h(z)}K^\alpha_{\varphi(z)}\rangle_\alpha.
$$

因此由内积的非退化性，

$$
 W^*K^\beta_z=\overline{h(z)}K^\alpha_{\varphi(z)},\qquad
 \|W^*k^\beta_z\|_\alpha^2
 =|h(z)|^2\frac{K_\alpha(\varphi(z),\varphi(z))}{K_\beta(z,z)}.
\tag{161.1}
$$

记 $p=n+1+\alpha$、$q=n+1+\beta$、$c_\gamma=\Gamma(n+1+\gamma)/(\pi^n\Gamma(\gamma+1))$，由第 154 章的核公式可将右侧写为

$$
 \frac{c_\alpha}{c_\beta}|h(z)|^2
     \frac{\delta(z)^q}{\delta(\varphi(z))^p}.
\tag{161.2}
$$

这一量若无统一上界，便能否定复合规则的有界性。它是必要测试，而高维一般情形下不能用其替换上一章的完整像测度判据。

定义算子本质范数 $\|W\|_{\mathrm e}=\inf\{\|W-L\|:L:A^2_\alpha\to A^2_\beta\text{ 为紧算子}\}$。对任意这样的 $L$，其伴随 $L^*$ 紧；因 $k^\beta_z$ 于边界弱趋零，有 $\|L^*k^\beta_z\|_\alpha\to0$。又有

$$
 \|W-L\|=\|W^*-L^*\|\ge
 \|W^*k^\beta_z\|_\alpha-\|L^*k^\beta_z\|_\alpha.
$$

取边界上极限及紧扰动下确界得到

$$
 \|W\|_{\mathrm e}\ge
 \limsup_{|z|\to1}|h(z)|
     \sqrt{\frac{K_\alpha(\varphi(z),\varphi(z))}{K_\beta(z,z)}}.
\tag{161.3}
$$

特别地，紧性要求右侧为零。对于任意规则 (160.1)，上述必要界要在已经构成有界算子的前提下作伴随和本质范数解释，不能直接对未定义在全空间上的规则取有界伴随。

## 161.2　Hilbert–Schmidt 的精确积分

在 Hilbert 空间间的有界算子 $T$ 若对原空间某一（因 Parseval 等式也对任一）完备标准正交基 $(e_j)$ 满足 $\sum_j\|Te_j\|^2<\infty$，称为 Hilbert–Schmidt 算子，其 Hilbert–Schmidt 范数平方就是这项和。

**定理 161.1。** 对 $\alpha,\beta>-1$，全纯 $h,\varphi$ 如上，规则 (160.1) 定义一个 Hilbert–Schmidt 算子的充要条件是

$$
 I=\int_{\mathbb B^n}|h(z)|^2K_\alpha(\varphi(z),\varphi(z))\,dV_\beta(z)<\infty .
\tag{161.4}
$$

成立时 $\|W\|_{\mathcal S_2}^2=I$，且它必紧。

**证明。** 取 $A^2_\alpha$ 的标准单项式基 $(e_\nu)$，核的对角展开 $\sum_\nu|e_\nu(w)|^2=K_\alpha(w,w)$ 来自再生核的正交基展开。如果 $W$ 已经是 Hilbert–Schmidt 算子，Tonelli 定理立刻给

$$
 \sum_\nu\|We_\nu\|_\beta^2
 =\int|h(z)|^2\sum_\nu|e_\nu(\varphi(z))|^2\,dV_\beta(z)=I.
$$

反过来，若 $I<\infty$，再生核下的点评价估计给

$$
 \|h(f\circ\varphi)\|_\beta^2
 \le\|f\|_\alpha^2
             \int |h(z)|^2 K_\alpha(\varphi(z),\varphi(z))\,dV_\beta(z).
$$

故规则确已定义有界算子，再由同一 Tonelli 等式得 Hilbert–Schmidt 条件和范数公式。最后令 $P_N$ 投影到正交基的前 $N$ 项。由 Cauchy–Schwarz 估计 $\|W(I-P_N)\|^2\le\sum_{j>N}\|We_j\|^2\to0$，所以 $W$ 是有限秩算子的算子范数极限，为紧算子。证毕。

当 $\sup|\varphi|\le R<1$ 且 $h\in A^2_\beta$ 时，(161.4) 自动有限，因为核对角在该内部闭球上有上界。实际上此时不仅 Hilbert–Schmidt，且属于每个正指数 Schatten 类：第 161.4 节给出有限秩逼近速率来证明这点。

## 161.3　对角线性收缩的完整谱

设 $\beta=\alpha$、$h=1$，并令 $\varphi(z)=(r_1z_1,\ldots,r_nz_n)$，其中 $0\le r_j\le1$。它保持球内。对标准单项式 $e_\nu$，有 $C_\varphi e_\nu=r^\nu e_\nu$，其中 $r^\nu=\prod_j r_j^{\nu_j}$，零的零次幂约定为 $1$。因此它是正半定对角算子，范数恰为 $1$（常数函数达到）。若 $R=\max_jr_j<1$，则 $r^\nu\le R^{|\nu|}$，故其对角元离开有限总次数层后一致趋零，算子紧。如果某 $r_j=1$，则 $e_{k\mathbf e_j}$ 构成无限正交不动向量序列，算子不紧。

对 $s>0$，紧情形下的 Schatten $s$ 次方和（非零奇异值按重数计数）恰为

$$
 \sum_\nu(r^\nu)^s
 =\prod_{j=1}^n\frac1{1-r_j^s}.
\tag{161.5}
$$

由非负多重级数逐坐标求和，甚至在有些 $r_j=0$ 时也成立。特别地，等比例收缩 $\varphi(z)=rz$、$0\le r<1$，第 $k$ 个总次数层有 $\binom{n+k-1}{n-1}$ 个特征值 $r^k$，Hilbert–Schmidt 范数平方为 $(1-r^2)^{-n}$，独立于 Bergman 权重。另由 (161.4) 计算同一范数时，核对角常数、权重及积分必须综合产生这同一个答案；不能只把点态核增长作为奇异值大小。

注意不能把紧算子的 Schatten 指数条件倒过来说成一切紧算子都属于每个正指数类；这里的结论由收缩率提供了远强于趋零的衰减。

## 161.4　内缩值域导致任意正指数的 Schatten 性

对第 161.2 节的内缩值域一般规则，设 $0<R<1$ 且 $|\varphi|\le R$，并假设 $h\in A^2_\beta$。令 $P_N$ 投影到总次数不超过 $N$ 的单项式空间，秩为

$$
 d_N=\binom{n+N}{n}.
$$

由核的齐次展开，对于 $|w|\le R$，有

$$
 \sum_{|\nu|>N}|e_\nu(w)|^2
 =c_\alpha\sum_{k>N}\frac{(p)_k}{k!}|w|^{2k}
 \le C_\rho\,\rho^{2N},
\tag{161.6}
$$

其中 $R<\rho<1$ 任意固定，$(p)_k=p(p+1)\cdots(p+k-1)$。最后不等式利用 $(p)_k/k!=O((k+1)^{p-1})$，且 $(R/\rho)^{2k}$ 足以控制这个多项式增长，因而尾和可被常数乘 $\rho^{2N}$ 控制。由 Cauchy–Schwarz，

$$
 \|W-WP_N\|\le C_\rho^{1/2}\|h\|_\beta\,\rho^N.
\tag{161.7}
$$

这先证明有界且紧。对紧 Hilbert 空间算子，奇异值按不增排列（从 $s_1$ 开始）时，$s_{d+1}(W)$ 是秩至多 $d$ 的算子逼近误差下确界。该结论可由奇异向量展开和前 $d+1$ 个奇异向量张成空间与任意秩至多 $d$ 的算子的核有非零交得到。因此 (161.7) 给 $s_{d_N+1}(W)\le C\rho^N$。因为 $d_N$ 为 $N$ 的 $n$ 次多项式，按相邻 $d_N$ 分段，对任意 $s>0$ 有

$$
 \sum_{j\ge d_0+1}s_j(W)^s
 \le C^s\sum_{N\ge0}(d_{N+1}-d_N)\rho^{Ns}<\infty .
$$

故 $W\in\mathcal S_s$ 对每个 $s>0$ 成立。内容上，这比 Hilbert–Schmidt 结论强得多，而假设下即使 $\varphi$ 非单射或者没有任何特殊代数形式也成立。

## 习题

<div data-mb-exercise="ch161-ex01">

**练习 161.1。** 证明 (161.1) 中的共轭位置，计算 $W^*k_z^\beta$ 的范数，并说明为何有界 $W$ 必使 (161.2) 有界。

</div>

<div data-mb-exercise="ch161-ex02">

**练习 161.2。** 对 $\varphi=\operatorname{id}$、$h=1$、$\beta=\alpha$，利用 (161.4) 判定是否 Hilbert–Schmidt；再用 (161.3) 和算子范数判断本质范数。

</div>

<div data-mb-exercise="ch161-ex03">

**练习 161.3。** $\varphi\equiv a$、$h\in A^2_\beta$ 时，用 (161.4) 求 Hilbert–Schmidt 范数，并与第 160 章的算子范数比较。

</div>

<div data-mb-exercise="ch161-ex04">

**练习 161.4。** 在 $\mathbb B^3$ 上取 $\varphi(z)=(z_1/2,z_2/3,0)$、$h=1$、$\alpha=\beta$。求其算子范数、Hilbert–Schmidt 范数平方，且判断其 $\mathcal S_s$ 成员关系（所有 $s>0$）。

</div>

<div data-mb-exercise="ch161-ex05">

**练习 161.5。** 对 $\varphi(z)=(z_1,z_2/2,\ldots,z_n/2)$、$h=1$、同权重，说明为何它有界但不紧，并利用 (161.3) 精确求本质范数。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十一章)
