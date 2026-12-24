# 第五十三章　让奇异值按任意指数可和：Schatten 范数与非交换 Hölder 估计

前两章所用的迹类与 Hilbert–Schmidt 类，分别读取奇异值的绝对和与平方和。在这两个条件之间及之外，还有许多有意义的可和指数。定义这样的量很容易，关键是算子相加和相乘时其奇异方向未必对齐，不能直接把奇异值当作逐项相乘的普通数列。本章从两组不同的奇异向量基出发，证明迹配对控制着这些范数，再用一个标量全纯函数的条带最大模界，把乘积估计从两个端点搬到任意合法指数。

## 53.1 两套奇异方向之间的迹不等式

沿用 $\mathcal H$ 为可分复 Hilbert 空间的约定，内积对第一项线性。对紧算子 $T$，$s_j(T)$ 表示递减的奇异值。若 $1\le p<\infty$，定义 Schatten 类及其范数
$$
 \mathcal S_p=\{T\text{ 紧}:\sum_j s_j(T)^p<\infty\},\qquad
 \|T\|_p=\left(\sum_j s_j(T)^p\right)^{1/p}.
$$
$p=\infty$ 时记 $\|T\|_\infty=\|T\|$ 为算子范数，容许所有有界算子；下文 $\mathcal S_\infty$ 用这一约定。有限秩算子的这些范数都有限。

**引理 53.1（von Neumann 迹不等式的有限测试形式）。** 若 $T$ 紧且 $F$ 有限秩，则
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
原算子 $T$ 的无穷展开可由算子范数截断，再在 $F^*$ 左乘后取迹极限；这些差的秩不超过 $\operatorname{rank}F$，故迹范数误差不超过该秩乘算子范数误差。对系数矩阵，每行之和、每列之和都至多一，由 Cauchy–Schwarz 和两组各自正交归一的向量族给出。于是左上 $k\times \ell$ 小块的系数和至多 $\min(k,\ell)$。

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
最后的等号是对角系数矩阵 $p_{ij}=1_{\{i=j\}}$ 的同一求和恒等式。应用于 $T$ 的有限奇异值截断与 $F$，再取极限，即得不等式。非负系数矩阵的这条比较也是为什么相互转动奇异方向并不会使迹配对超过同序配对的原因。关于更一般的 Schatten 迹不等式，见 [相关研究论文](https://arxiv.org/abs/1906.00758)。

## 53.2 从配对读出范数并完成空间

**定理 53.2（Schatten 范数的有限对偶读数）。** 若 $1<p<\infty$，$1/p+1/p'=1$，则对紧算子 $T$（允许所定义的范数为无穷），
$$
 \|T\|_p=\sup\{|\operatorname{Tr}(F^*T)|:\ F\text{ 有限秩},\ \|F\|_{p'}\le1\}.
$$
尤其 $\mathcal S_p$ 在此范数下完备，有限秩在其中稠密，并对有界算子 $A,B$ 满足
$$
 \|ATB\|_p\le\|A\|\,\|T\|_p\,\|B\|.
$$

**证明。** 上界由引理 53.1 与数列 Hölder 不等式给出。若前 $N$ 项奇异值至少有一项为正，以 $T$ 的同一组奇异方向定义
$$
 F_N=\sum_{j\le N}
        \frac{s_j(T)^{p-1}}{(\sum_{i\le N}s_i(T)^p)^{1/p'}} R_{u_j,v_j}.
$$
由 $(p-1)p'=p$ 可知 $\|F_N\|_{p'}=1$。同时 $\operatorname{Tr}(F_N^*T)=(\sum_{j\le N}s_j(T)^p)^{1/p}$，令 $N\to\infty$ 得反向。当 $T=0$ 时两边为零。由对偶测试式即得三角不等式和齐次性，算子范数由第一奇异值给出 $\|T\|\le\|T\|_p$，所以非退化。对 $\mathcal S_p$ Cauchy 列取算子范数下的紧算子极限；每个固定的有限秩迹测试连续，故 Cauchy 界传到极限并对这些测试取上确界。由上式即知极限同样属于 $\mathcal S_p$，且原列在该范数下收敛。奇异值截断误差恰为 $\ell^p$ 尾范数，故有限秩稠密。

最后核对理想性质。对紧 $T$ 与任意整数 $n\ge0$，
$$
 s_{n+1}(T)=\inf_{\operatorname{rank}G\le n}\|T-G\|.
$$
截断到前 $n$ 个奇异方向可达该距离上界。反向若 $s_{n+1}>0$，任意秩至多 $n$ 的 $G$ 在前 $n+1$ 个右奇异向量的张成空间内存在一个单位核向量 $v$，因维数不足；于是 $\|(T-G)v\|=\|Tv\|\ge s_{n+1}$。若 $s_{n+1}=0$，下界平凡。对 $ATB$ 用 $AGB$ 作秩至多 $n$ 的近似，因此 $s_{n+1}(ATB)\le\|A\|\|B\|s_{n+1}(T)$。各项取 $p$ 次幂求和就得理想估计。对 $p=1$，第五十一章已经给出完备性和相同性质；对 $p=\infty$，它们分别还原为有界算子空间的完备性与算子范数的乘积界。

## 53.3 乘积的指数如何相加

**定理 53.3（非交换 Hölder 不等式）。** 设 $1\le p,q,r\le\infty$，且 $1/r=1/p+1/q$（$1/\infty=0$）。若 $A\in\mathcal S_p,B\in\mathcal S_q$，则 $AB\in\mathcal S_r$ 且
$$
 \|AB\|_r\le\|A\|_p\|B\|_q .
$$

**证明。** 若有一个因子指数为 $\infty$，就是理想估计。先处理有限秩算子、$p,q$ 均有限的情况，归一化 $\|A\|_p=\|B\|_q=1$，零算子情形平凡。若 $r=1$，则 $q=p'$。对任意收缩算子 $C$，引理 53.1 和数列 Hölder 给
$$
 |\operatorname{Tr}(CAB)|\le\|CA\|_p\|B\|_{p'}\le1 .
$$
用第五十一章的迹范数对偶便有 $\|AB\|_1\le1$。

剩下 $1<r<\infty$，于是 $1<p,q<\infty$。取 $\theta=p'/q$，则 $0<\theta<1$，且
$$
 \frac1r=\frac{1-\theta}{p}+\theta,\qquad
 \frac1{r'}=\frac{1-\theta}{p'}.
$$
给任意有限秩 $C$ 满足 $\|C\|_{r'}=1$。在 $B,C$ 各自的奇异值展开中，只对正奇异值作幂次变化：定义全纯算子族
$$
 B(z)=\sum_j s_j(B)^{q z/p'} R_{u_j,v_j},
 \qquad C(z)=\sum_j s_j(C)^{r'(1-z)/p'} R_{\widetilde u_j,\widetilde v_j}.
$$
对正实底数取实对数定义复幂；零奇异值直接省略，不给 $0^0$ 指派值。$B(\theta)=B$、$C(\theta)=C$。在 $\operatorname{Re}z=0$ 时有 $\|B(z)\|\le1,\ \|C(z)\|_{p'}=1$；在 $\operatorname{Re}z=1$ 时则有 $\|B(z)\|_{p'}=1,\ \|C(z)\|\le1$。

构造标量全纯函数 $\Phi(z)=\operatorname{Tr}(C(z)A B(z))$。它因有限秩和正奇异值的实部幂在闭条带上有界。注意这里使用 $C(z)$ 而不是 $C(z)^*$，以保证关于 $z$ 的全纯性。在左边界，理想估计控制 $AB(z)$ 的 $\mathcal S_p$ 范数，再用迹配对与 $\|C(z)\|_{p'}$ 得 $|\Phi|\le1$；在右边界，使用刚证的乘积到 $\mathcal S_1$ 的不等式并乘 $\|C(z)\|$，同样得到 $|\Phi|\le1$。三线定理给 $|\Phi(\theta)|\le1$；它在此只用有界条带形式，也可直接以 $\exp(\varepsilon(z^2-1))\Phi(z)$ 在大矩形上应用最大模原理后令 $\varepsilon\downarrow0$。所以
$$
 |\operatorname{Tr}(CAB)|\le1 .
$$
让 $C$ 遍历上述测试（其伴随也遍历同范数测试），定理 53.2 就给 $\|AB\|_r\le1$。

最后对一般 $A,B$ 取有限秩奇异值截断 $A_n,B_n$。用已经证明的有限秩不等式，
$$
 \|A_nB_n-A_mB_m\|_r
 \le\|A_n-A_m\|_p\|B_n\|_q+\|A_m\|_p\|B_n-B_m\|_q .
$$
故这些积在 $\mathcal S_r$ 的完备范数下收敛；算子范数极限又确是 $AB$，所以得到同一个极限，且范数不等式保持。反过来，这个证明并没有把 $s_j(AB)$ 错当作两个奇异值列的逐项乘积；配对与条带步骤承担了方向不一致的困难。

## 习题

<div data-mb-exercise="ch53-ex01">

**53.1　指数大小决定空间包含。** 证明 $1\le p<q<\infty$ 时 $\mathcal S_p\subset\mathcal S_q$ 且 $\|T\|_q\le\|T\|_p$；用一个对角算子说明包含可以是严格的。

</div>

<div data-mb-exercise="ch53-ex02">

**53.2　投影为何能达到乘积界。** 若 $P$ 为正秩 $n$ 的正交投影，求 $\|P\|_p$，并核对取 $A=B=P$ 时定理 53.3 精确取等（包括 $\infty$ 指数）。

</div>

<div data-mb-exercise="ch53-ex03">

**53.3　一对不对齐的秩一方向。** 取 $A=R_{x,y}$、$B=R_{u,v}$，四向量均非零。求任意 Schatten 范数下的乘积大小，并给出定理 53.3 在此处取等的条件。

</div>

<div data-mb-exercise="ch53-ex04">

**53.4　找出使配对最大的测试。** 在二维空间取矩阵 $T=\begin{pmatrix}0&2\\1&0\end{pmatrix}$。对 $p=3$，求 $\|T\|_3$，写一个 $\|F\|_{3/2}=1$ 且 $\operatorname{Tr}(F^*T)=\|T\|_3$ 的显式测试矩阵。

</div>

<div data-mb-exercise="ch53-ex05">

**53.5　乘积改善可和性却未必改善到迹类。** 在 $\ell^2$ 上令 $A e_j=j^{-1/3}e_j$。说明 $A\in\mathcal S_4$ 但 $A\notin\mathcal S_2$，而 $A^2\in\mathcal S_2$ 但 $A^2\notin\mathcal S_1$。核对非交换 Hölder 界能给出的准确指数结论。

</div>

[本章习题解答](SOLUTIONS.md#第五十三章)
