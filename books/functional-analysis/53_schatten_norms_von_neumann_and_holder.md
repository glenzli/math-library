# 第五十三章　Schatten 范数与非交换 Hölder 不等式

Schatten 类由紧算子的奇异值序列的可和指数确定，迹类与 Hilbert–Schmidt 类分别为指数一和二的情形。由于算子的奇异方向通常不同，乘积的 Schatten 范数不能由奇异值逐项相乘直接确定。本章证明 von Neumann 迹不等式与 Schatten 范数的对偶表征，再利用三线定理导出非交换 Hölder 不等式。

## 53.1 von Neumann 迹不等式

沿用 $\mathcal H$ 为可分复 Hilbert 空间的约定，内积对第一项线性。对紧算子 $T$，$s_j(T)$ 表示递减的奇异值。若 $1\le p<\infty$，定义 Schatten 类及其范数
$$
 \mathcal S_p=\{T\text{ 紧}:\sum_j s_j(T)^p<\infty\},\qquad
 \|T\|_p=\left(\sum_j s_j(T)^p\right)^{1/p}.
$$
$p=\infty$ 时记 $\|T\|_\infty=\|T\|$ 为算子范数，定义于全部有界算子；下文 $\mathcal S_\infty$ 用这一约定。有限秩算子的这些范数都有限。

**引理 53.1（von Neumann 迹不等式的有限秩形式）。** 若 $T$ 紧且 $F$ 有限秩，则
$$
 |\operatorname{Tr}(F^*T)|\le \sum_j s_j(F)s_j(T).
$$
右侧因 $F$ 有限秩而是有限和。

**证明。** 写 $T=\sum_i t_i R_{u_i,v_i}$、$F=\sum_j b_j R_{a_j,c_j}$，其中 $t_i,b_j$ 是奇异值，均取递减排列。对有限部分展开迹的秩一公式并取绝对值，得到
$$
 |\operatorname{Tr}(F^*T)|\le
       \sum_{i,j}t_i b_j p_{ij},\qquad
 p_{ij}=|\langle u_i,a_j\rangle\langle c_j,v_i\rangle|.
$$
原算子 $T$ 的无穷展开可由算子范数截断，再在 $F^*$ 左乘后取迹极限；截断误差左乘后所得算子的秩不超过 $\operatorname{rank}F$，故迹范数误差不超过该秩乘算子范数误差。系数矩阵的各行和及各列和均不超过一，此结论由 Cauchy–Schwarz 及 Bessel 不等式推出。于是左上 $k\times \ell$ 小块的系数和至多 $\min(k,\ell)$。

对非负递减的有限数列 $x_i,y_j$，末尾补零可写 $x_i=\sum_{k\ge i}(x_k-x_{k+1})$，$y_j$ 同理。对任意这样的系数矩阵，
$$
\begin{aligned}
 \sum_{i,j}x_i y_j p_{ij}
 &=\sum_{k,\ell}(x_k-x_{k+1})(y_\ell-y_{\ell+1})
                   \sum_{i\le k,\ j\le\ell}p_{ij}\\
 &\le\sum_{k,\ell}(x_k-x_{k+1})(y_\ell-y_{\ell+1})\min(k,\ell)
  =\sum_i x_i y_i .
\end{aligned}
$$
最后的等号是单位对角系数矩阵 $p_{ij}=1_{\{i=j\}}$ 的同一求和恒等式。应用于 $T$ 的有限奇异值截断与 $F$，再取极限，即得不等式。该非负矩阵估计表明，不同奇异方向之间的迹配对不能超过奇异值的同序配对。关于更一般的 Schatten 迹不等式，见 [相关研究论文](https://arxiv.org/abs/1906.00758)。

## 53.2 Schatten 范数的对偶表示与完备性

**定理 53.2（Schatten 范数的有限秩对偶表示）。** 若 $1<p<\infty$，$1/p+1/p'=1$，则对紧算子 $T$（允许所定义的范数为无穷），
$$
 \|T\|_p=\sup\{|\operatorname{Tr}(F^*T)|:\ F\text{ 有限秩},\ \|F\|_{p'}\le1\}.
$$
尤其 $\mathcal S_p$ 在此范数下完备，有限秩在其中稠密，并对有界算子 $A,B$ 满足
$$
 \|ATB\|_p\le\|A\|\,\|T\|_p\,\|B\|.
$$

**证明。** 上界由引理 53.1 与数列 Hölder 不等式给出。若 $T\ne0$，取前 $N$ 个奇异值（至少一个为正），有限秩情形只对存在的正奇异值项求和。沿 $T$ 的奇异方向构造有限秩算子
$$
 F_N=\sum_{j\le N}
        \frac{s_j(T)^{p-1}}{(\sum_{i\le N}s_i(T)^p)^{1/p'}} R_{u_j,v_j}.
$$
由 $(p-1)p'=p$ 知 $\|F_N\|_{p'}=1$，而 $\operatorname{Tr}(F_N^*T)=(\sum_{j\le N}s_j(T)^p)^{1/p}$，故令 $N\to\infty$ 得下界（有限秩时正奇异值全部包含即可）。若 $T=0$，等式直接成立。由于紧算子的有限线性组合仍紧，有限秩对偶表示给出 $\|T+S\|_p\le\|T\|_p+\|S\|_p$，故 $\mathcal S_p$ 对加法封闭；齐次性及 $\|T\|\le\|T\|_p$ 给其余范数性质。对 $\mathcal S_p$ 中的 Cauchy 列 $T_n$，在算子范数下收敛于紧算子 $T$。给定 $\eta>0$，对充分大的 $n,m$，有 $\|T_n-T_m\|_p\le\eta$。固定任一满足 $\|F\|_{p'}\le1$ 的有限秩算子并令 $m\to\infty$，得 $|\operatorname{Tr}(F^*(T_n-T))|\le\eta$；再取上确界得 $\|T_n-T\|_p\le\eta$。因此 $T\in\mathcal S_p$ 且 $T_n$ 在 Schatten 范数下收敛于 $T$。奇异值截断误差恰为 $\ell^p$ 尾范数，故有限秩稠密。

最后证明理想性质。对紧 $T$ 与任意整数 $n\ge0$，
$$
 s_{n+1}(T)=\inf_{\operatorname{rank}G\le n}\|T-G\|.
$$
截断至前 $n$ 个奇异方向达到所给距离上界。反向若 $s_{n+1}>0$，任意秩至多 $n$ 的 $G$ 在前 $n+1$ 个右奇异向量的张成空间内存在一个单位核向量 $v$，这是由维数关系推出的；于是 $\|(T-G)v\|=\|Tv\|\ge s_{n+1}$。若 $s_{n+1}=0$，下界平凡。对 $ATB$ 用 $AGB$ 作秩至多 $n$ 的近似，因此 $s_{n+1}(ATB)\le\|A\|\|B\|s_{n+1}(T)$。逐项取 $p$ 次幂求和就得理想估计。对 $p=1$，第五十一章已经给出完备性和相同性质；对 $p=\infty$，它们分别还原为有界算子空间的完备性与算子范数的乘积界。

## 53.3 非交换 Hölder 不等式

**定理 53.3（非交换 Hölder 不等式）。** 设 $1\le p,q,r\le\infty$，且 $1/r=1/p+1/q$（$1/\infty=0$）。若 $A\in\mathcal S_p,B\in\mathcal S_q$，则 $AB\in\mathcal S_r$ 且
$$
 \|AB\|_r\le\|A\|_p\|B\|_q .
$$

**证明。** 若有一个因子指数为 $\infty$，结论由理想估计得到。先处理两个因子均为有限秩且 $p,q<\infty$ 的情形，归一化 $\|A\|_p=\|B\|_q=1$（零因子的结论显然）。若 $r=1$，则 $q=p'$。任取收缩算子 $C$，使有限秩测试 $F=(CA)^*$ 与紧算子 $B$ 配对，由引理 53.1、伴随保持奇异值及数列 Hölder 不等式得
$$
 |\operatorname{Tr}(CAB)|\le\|CA\|_p\|B\|_{p'}\le1 .
$$
用第五十一章的迹范数对偶便有 $\|AB\|_1\le1$。

以下考虑 $1<r<\infty$，于是 $1<p,q<\infty$。取 $\theta=p'/q$，则 $0<\theta<1$，且
$$
 \frac1r=\frac{1-\theta}{p}+\theta,\qquad
 \frac1{r'}=\frac{1-\theta}{p'}.
$$
任取有限秩 $C$ 满足 $\|C\|_{r'}=1$。在 $B,C$ 各自的奇异值展开中，只对正奇异值作幂次变化：定义全纯算子族
$$
 B(z)=\sum_j s_j(B)^{q z/p'} R_{u_j,v_j},
 \qquad C(z)=\sum_j s_j(C)^{r'(1-z)/p'} R_{\widetilde u_j,\widetilde v_j}.
$$
对正实底数取实对数定义复幂；零奇异值直接省略，从而无需定义 $0^0$。$B(\theta)=B$、$C(\theta)=C$。在条带边界 $\operatorname{Re}z=0$ 上有 $\|B(z)\|\le1,\ \|C(z)\|_{p'}=1$；在条带另一边界 $\operatorname{Re}z=1$ 上则有 $\|B(z)\|_{p'}=1,\ \|C(z)\|\le1$。

构造标量全纯函数 $\Phi(z)=\operatorname{Tr}(C(z)A B(z))$。各算子族均为有限秩，且正奇异值的复幂在闭条带内有界，故该函数在闭条带内有界。注意这里使用 $C(z)$ 而不是 $C(z)^*$，以保证关于 $z$ 的全纯性。在左边界，理想估计控制 $AB(z)$ 的 $\mathcal S_p$ 范数，再用迹配对与 $\|C(z)\|_{p'}$ 得 $|\Phi|\le1$；在右边界，利用已证的乘积属于 $\mathcal S_1$ 的不等式并乘 $\|C(z)\|$，同样得到 $|\Phi|\le1$。三线定理得 $|\Phi(\theta)|\le1$；这里采用三线定理的有界条带形式，也可直接以 $\exp(\varepsilon(z^2-1))\Phi(z)$ 在大矩形上应用最大模原理后令 $\varepsilon\downarrow0$。所以
$$
 |\operatorname{Tr}(CAB)|\le1 .
$$
令 $C$ 遍历上述有限秩算子（取伴随保持其范数及测试范围），定理 53.2 得 $\|AB\|_r\le1$。

最后对一般 $A,B$ 取有限秩奇异值截断 $A_n,B_n$。用已经证明的有限秩不等式，
$$
 \|A_nB_n-A_mB_m\|_r
 \le\|A_n-A_m\|_p\|B_n\|_q+\|A_m\|_p\|B_n-B_m\|_q .
$$
故这些积在 $\mathcal S_r$ 的完备范数下收敛；算子范数极限又确是 $AB$，由极限唯一性可知范数不等式仍成立。上述证明利用迹配对与条带插值，不要求 $s_j(AB)$ 等于两个因子的奇异值逐项乘积。

## 习题

<div data-mb-exercise="ch53-ex01">

**53.1　Schatten 类的严格包含关系。** 证明 $1\le p<q<\infty$ 时 $\mathcal S_p\subset\mathcal S_q$ 且 $\|T\|_q\le\|T\|_p$；用一个对角算子说明包含可以是严格的。

</div>

<div data-mb-exercise="ch53-ex02">

**53.2　投影算子与 Hölder 界的取等。** 若 $P$ 为正秩 $n$ 的正交投影，求 $\|P\|_p$，并核对取 $A=B=P$ 时定理 53.3 精确取等（包括 $\infty$ 指数）。

</div>

<div data-mb-exercise="ch53-ex03">

**53.3　秩一算子乘积的范数估计。** 取 $A=R_{x,y}$、$B=R_{u,v}$，四向量均非零。计算乘积的任意 Schatten 范数，并给出定理 53.3 在此处取等的条件。

</div>

<div data-mb-exercise="ch53-ex04">

**53.4　有限维 Schatten 对偶范数的取等。** 在二维空间取矩阵 $T=\begin{pmatrix}0&2\\1&0\end{pmatrix}$。对 $p=3$，求 $\|T\|_3$，写一个 $\|F\|_{3/2}=1$ 且 $\operatorname{Tr}(F^*T)=\|T\|_3$ 的显式矩阵。

</div>

<div data-mb-exercise="ch53-ex05">

**53.5　非交换 Hölder 不等式的指数反例。** 在 $\ell^2$ 上令 $A e_j=j^{-1/3}e_j$。证明 $A\in\mathcal S_4$ 但 $A\notin\mathcal S_2$，而 $A^2\in\mathcal S_2$ 但 $A^2\notin\mathcal S_1$。说明非交换 Hölder 不等式给出的可和指数结论。

</div>

[本章习题解答](SOLUTIONS.md#第五十三章)
