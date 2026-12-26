# 第一百二十一章　从外幂的奇异值乘积到非交换 Hölder 不等式

标量可积函数相乘时，两个函数的幂次范数通过 Hölder 不等式控制乘积的可积性。对于一般矩阵，虽然也有由奇异值定义的 Schatten 范数，但乘积的奇异值未必就是两个奇异值列逐项相乘；尤其不能通过任意重新排列两个矩阵的奇异向量而假定它们同时对角化。本章建立更稳健的替代关系：最大的若干个奇异值的乘积可以借助外幂空间得到统一控制。这种乘积主序在可逆情形化为对数的普通主序，再通过凸函数转为幂次和估计。由此给出有限维非交换 Hölder 不等式的完整证明，包括不可逆矩阵和无穷指数的边界情形。

## 121.1　奇异值逐项乘法为何不正确

例如令 $A=\operatorname{diag}(2,1)$，$B=\operatorname{diag}(1,2)$。两者奇异值的非增排列均为 $(2,1)$，但 $AB=2I$ 的奇异值为 $(2,2)$。后一个奇异值 $2$ 甚至大于两个奇异值列后一个坐标的乘积 $1$。尽管如此，最大奇异值仍不超过最大两个奇异值之积，且全体奇异值之积在这里相等。以下推广到任意前 $k$ 个坐标的乘积。

令 $\bigwedge^k\mathbb C^n$ 为第 $k$ 外幂空间，赋标准 Hilbert 内积：从任意一组正交归一基 $e_1,\ldots,e_n$ 中取严格递增指标的楔积 $e_{i_1}\wedge\cdots\wedge e_{i_k}$ 为正交归一基。这个内积也可写为楔积向量间内积矩阵的行列式，所以不依赖选取哪一组正交归一基。

对线性算子 $A$ 定义
$$
\bigwedge^k A(v_1\wedge\cdots\wedge v_k)=Av_1\wedge\cdots\wedge Av_k.
$$
右侧对各向量是交替多线性的，由外幂的定义给出良定义的线性算子。直接在楔积生成元上可知 $\bigwedge^k(AB)=(\bigwedge^k A)(\bigwedge^k B)$。

**命题 121.1（外幂范数）。** 对 $1\le k\le n$，
$$
\left\|\bigwedge^k A\right\|_\infty=\prod_{j=1}^k s_j(A).
$$

**证明。** 由奇异值分解 $A=UDV^*$，外幂取乘积后，$\bigwedge^k U,\bigwedge^k V^*$ 为幺正（保持正交归一楔积基）。对角 $D$ 的外幂在上述楔积基中仍为对角，其特征值为所有 $k$ 个不同指标的奇异值乘积。非增排列保证最大值正好是 $s_1(A)\cdots s_k(A)$；当秩不足 $k$ 时所有这些乘积为零，也符合公式。证毕。

**推论 121.2（奇异值乘积主序）。** 对任意 $A,B\in M_n(\mathbb C)$，任意 $1\le k\le n$，
$$
\prod_{j=1}^k s_j(AB)\le\prod_{j=1}^k s_j(A)s_j(B).
\tag{121.1}
$$
若 $k=n$，等号成立。

**证明。** 外幂范数由乘积算子的亚乘性控制，于是命题 121.1 立即给不等式。对 $k=n$，外幂空间一维，$\bigwedge^n A$ 为乘以 $\det A$，所以 $\prod_{j=1}^n s_j(A)=|\det A|$，由行列式乘法性得等号，奇异矩阵时亦成立。证毕。

## 121.2　从对数主序到幂次和

先证明一个纯粹的实序列事实。记实数 $x$ 的正部为 $x_+=\max(x,0)$。

**引理 121.3（主序与凸指数函数）。** 设两个非增实序列 $x_1,\ldots,x_n$ 和 $y_1,\ldots,y_n$ 满足
$$
\sum_{i=1}^k x_i\le\sum_{i=1}^k y_i\quad(1\le k\le n),\qquad
\sum_i x_i=\sum_i y_i.
$$
则对任意实 $r>0$，
$$
\sum_i e^{r x_i}\le\sum_i e^{r y_i}.
$$

**证明。** 对任意 $t\in\mathbb R$，由排列的非增性，
$$
\sum_i(x_i-t)_+=\max_{0\le k\le n}\left(\sum_{i=1}^k x_i-kt\right)
\le\max_{0\le k\le n}\left(\sum_{i=1}^k y_i-kt\right)
=\sum_i(y_i-t)_+,
$$
其中 $k=0$ 为空和。选实数 $a,b$ 使所有 $x_i,y_i$ 落在 $[a,b]$ 内。指数函数可写成
$$
e^{r u}=e^{ra}+r e^{ra}(u-a)+\int_a^b r^2e^{rt}(u-t)_+\,dt
\qquad(a\le u\le b).
$$
此公式由积分两次或微积分基本定理得到。将其对 $x_i$、$y_i$ 分别求和，常数项相等，线性项由总和相等而抵消，积分则由正部不等式及非负权 $r^2e^{rt}$ 控制。证毕。

**命题 121.4（奇异值的幂次和不等式）。** 对 $A,B\in M_n$ 及任意实 $r>0$，
$$
\sum_i s_i(AB)^r\le\sum_i (s_i(A)s_i(B))^r.
\tag{121.2}
$$

**证明。** 首先假定两矩阵可逆，故相关奇异值全部严格正。令 $x_i=\log s_i(AB)$、$y_i=\log(s_i(A)s_i(B))$。两列均非增，因为正的非增序列逐项乘积仍非增。由 (121.1) 得对数前缀和不等式、全和相等；引理 121.3 给出 (121.2)。

一般情形以奇异值分解构造可逆逼近。若 $A=U\operatorname{diag}(s_i(A))V^*$，置
$$
A_\varepsilon=U\operatorname{diag}(s_i(A)+\varepsilon)V^*,\qquad\varepsilon>0.
$$
同样构造 $B_\varepsilon$，两者范数逼近 $A,B$，乘积也范数逼近。奇异值随矩阵算子范数连续，例如由 $s_j(A)=\min_{\dim L=n-j+1}\max_{\xi\in L,\ \|\xi\|=1}\|A\xi\|$（对 $A^*A$ 应用有限维极小极大原理）得到 $|s_j(A)-s_j(C)|\le\|A-C\|_\infty$。将可逆情形应用到 $A_\varepsilon,B_\varepsilon$ 后令 $\varepsilon\downarrow0$，所有有限个奇异值的 $r$ 次幂连续到零，得到一般结论。证毕。

注意这里只对全部严格正的奇异值取对数；奇异矩阵不能直接把 $\log0$ 代入普通实序列主序公式。

## 121.3　Schatten Hölder 不等式

**定理 121.5（非交换 Hölder）。** 对 $1\le p,q,r\le\infty$ 满足 $1/r=1/p+1/q$（约定 $1/\infty=0$），任意有限方阵 $A,B$ 有
$$
\|AB\|_r\le\|A\|_p\|B\|_q.
\tag{121.3}
$$
常数一与矩阵维数无关，且不能减小。

**证明。** 先设 $p,q<\infty$，因指数关系 $r$ 有限，$p/r,q/r\ge1$ 且互为共轭指数（在两个指数都有限时实际上均大于一）。由 (121.2) 与标量 Hölder，
$$
\begin{aligned}
\|AB\|_r^r
&\le\sum_i s_i(A)^r s_i(B)^r\\
&\le\left(\sum_i s_i(A)^p\right)^{r/p}
       \left(\sum_i s_i(B)^q\right)^{r/q}
=\|A\|_p^r\|B\|_q^r.
\end{aligned}
$$
取 $r$ 次根得结论。当 $p=\infty$，指数关系给 $r=q$；当 $q=\infty$，给 $r=p$。两种情形均由命题 120.4 的理想性质得；两者皆无穷时即算子范数的亚乘性。常数不能减小，因为取 $A=B$ 为任意秩一正交投影，$AB=A$ 且所有 Schatten 范数都是一。证毕。

此式不要求矩阵自伴、正或对易。若两个矩阵恰有奇异值适当对齐，(121.2) 的界可取到，但证明并不假定这种对齐存在。另一个容易混淆之处是指数范围：这里明确要求 $r\ge1$ 才称它为 Schatten 范数不等式；幂次和估计实际上对 $r>0$ 都成立，但当 $r<1$ 时，对应量不再是范数。

## 121.4　乘积迭代、夹乘与归一迹

**推论 121.6（多项乘积的迹界）。** 设 $A_1,\ldots,A_m\in M_n$，$1\le p_j\le\infty$，且 $\sum_{j=1}^m1/p_j=1$。则
$$
|\operatorname{Tr}(A_1\cdots A_m)|\le\|A_1\cdots A_m\|_1
\le\prod_{j=1}^m\|A_j\|_{p_j}.
$$

**证明。** 令 $r_k$ 满足 $1/r_k=\sum_{j=1}^k1/p_j$，则每个 $r_k\in[1,\infty]$，且 $r_m=1$。对第 $k$ 项连续应用 (121.3) 得 $\|A_1\cdots A_k\|_{r_k}\le\prod_{j=1}^k\|A_j\|_{p_j}$；最后用 (120.2) 的 $p=1,q=\infty$ 取对偶矩阵 $I$，得到迹的绝对值界。证毕。

这也给一个有用的夹乘控制：若 $A,B\in M_n$ 且 $p\ge1$，则
$$
\|A^*B A\|_p\le\|A\|_{2p}\|B A\|_{2p}\le\|B\|_\infty\|A\|_{2p}^2.
$$
第一步取两个 $2p$ 指数（$p=\infty$ 时按 $2\infty=\infty$），第二步是理想性质。特别地，若 $B\ge0$，有 $\operatorname{Tr}(A^*BA)\le\|B\|_\infty\|A\|_2^2$，与正算子序控制一致。

若改用归一迹 $\tau=\operatorname{Tr}/n$，定义有限指数的 $\|A\|_{p,\tau}=n^{-1/p}\|A\|_p$，仍令无穷范数不变。由于 $n^{-1/r}=n^{-1/p}n^{-1/q}$，(121.3) 归一化后常数仍为一；多项迹界也相应保持。这为进一步研究有忠实正规迹的无限维代数打下基础，但本章的外幂与有限奇异值证明本身尚不等于无限维非交换 $L^p$ 理论，后者需要额外的谱分布和完备化处理。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十一章)

<div data-mb-exercise="ch121-ex01">

**练习 121.1（外幂的零与最大值）。** 取 $A=\operatorname{diag}(5,3,2,0)$，求各个 $\|\bigwedge^k A\|_\infty$（$1\le k\le4$）。若换成任意秩二矩阵，哪个外幂必为零？

</div>

<div data-mb-exercise="ch121-ex02">

**练习 121.2（主序而非逐项界）。** 取正文开头的 $A=\operatorname{diag}(2,1)$、$B=\operatorname{diag}(1,2)$。逐个检验 (121.1) 的两个 $k$ 值，并比较两边的 $r=2$ 幂次和。

</div>

<div data-mb-exercise="ch121-ex03">

**练习 121.3（显示常数一的非平凡取等）。** 设 $A=B=\operatorname{diag}(3,1)$，取 $p=q=4,r=2$，计算 (121.3) 两边并判断是否取等。再将 $B$ 改成 $\operatorname{diag}(1,3)$，比较结果。

</div>

<div data-mb-exercise="ch121-ex04">

**练习 121.4（夹乘中的迹范数）。** 对 $A=\begin{pmatrix}1&2\\0&1\end{pmatrix}$、$B=\operatorname{diag}(2,1)$，计算 $\|A^*BA\|_1$ 与 $\|B\|_\infty\|A\|_2^2$。指出不等式哪一边可直接用迹计算而不用求奇异值。

</div>

<div data-mb-exercise="ch121-ex05">

**练习 121.5（三指数的归一一致性）。** 取 $p_1=2,p_2=4,p_3=4$。证明
$$
|\tau(ABC)|\le\|A\|_{2,\tau}\|B\|_{4,\tau}\|C\|_{4,\tau}
$$
对 $M_n$ 的归一迹成立，并给出单位矩阵使等号成立。若仅将左端迹替换为普通迹而其余范数仍归一，常数一是否还成立？

</div>
