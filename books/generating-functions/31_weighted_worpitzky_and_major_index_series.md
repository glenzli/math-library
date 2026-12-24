# 第三十一章　给有序字排序，怎样得到带权 Worpitzky 恒等式

字母表 $\{0,1,\dots,m\}$ 上长为 $n$ 的字有 $(m+1)^n$ 个。如果先把坐标按字母大小排好，这个数却会拆成一批与排列下降有关的二项式系数。决定分拆方式的是相等字母：同值按原坐标排序，某些相邻位置便不能再取相同的值。若字母 $a$ 同时带权 $q^a$，强制升高的位置还会对权重留下不同的贡献。

## 31.1 从一个字中分离排列与填值

固定整数 $n\ge1$、$m\ge0$。写 $\mathfrak S_n$ 为 $[n]=\{1,\dots,n\}$ 的排列集。对 $\sigma=(\sigma_1,\dots,\sigma_n)$，定义

$$
D(\sigma)=\{j:1\le j<n,\ \sigma_j>\sigma_{j+1}\},\quad d(\sigma)=|D(\sigma)|,
$$

并记 $\operatorname{maj}(\sigma)=\sum_{j\in D(\sigma)}j$、$\operatorname{comaj}(\sigma)=\sum_{j\in D(\sigma)}(n-j)$，分别为两个下降位置和。字 $w=(w_1,\dots,w_n)$ 的权取 $q^{w_1+\cdots+w_n}$，其中 $q$ 为形式变量。

按 $(w_i,i)$ 从小到大排列原坐标：先比较字母，同值时较小的坐标在前。所得坐标次序是一个排列 $\sigma$，排序后的值 $a_j=w_{\sigma_j}$ 非降。若 $j\in D(\sigma)$，则 $\sigma_j>\sigma_{j+1}$，这两项不能同值，必有 $a_j<a_{j+1}$。反过来，若给定 $\sigma$ 和一列非降的 $a_j\in\{0,\dots,m\}$，在每个下降位置都严格增加，则用 $w_{\sigma_j}=a_j$ 恢复字。每段同值的 $a_j$ 在 $\sigma$ 中没有下降，故那一段按坐标递增，原来的排序规则确实会恢复 $\sigma$。

令

$$
b_j=a_j-|\{i\in D(\sigma):i<j\}|\qquad(1\le j\le n).
$$

相邻两项在下降处原本至少差一；去掉这一单位后仍非降。在非下降处，两项减去相同的数，故也仍非降。因为 $b_1=a_1\ge0$、$b_n=a_n-d(\sigma)\le m-d(\sigma)$，所以 $0\le b_1\le\cdots\le b_n\le m-d(\sigma)$。反向将每个位置的差额加回便恢复合法的 $a_j$。每个下降 $i$ 在右侧 $n-i$ 个位置各减去一单位，因此

$$
a_1+\cdots+a_n=b_1+\cdots+b_n+\operatorname{comaj}(\sigma).
$$

## 31.2 有限字母表与首项系数

令 $P_{n,L}(q)=\sum q^{b_1+\cdots+b_n}$，对 $0\le b_1\le\cdots\le b_n\le L$ 求和；当 $L<0$ 时定义为零。当 $L\ge0$ 时将序列反读得到宽不超过 $L$ 的 $n$ 行分拆，故由[第十三章](13_q_binomial_and_rectangular_partitions.md)的约定，$P_{n,L}(q)=\left[\begin{smallmatrix}n+L\\n\end{smallmatrix}\right]_q$。写 $[m+1]_q=1+q+\cdots+q^m$，则上述双射直接给出

$$
[m+1]_q^n
=\sum_{\sigma\in\mathfrak S_n}
 q^{\operatorname{comaj}(\sigma)}P_{n,m-d(\sigma)}(q).
$$

同一等式也可将 $\operatorname{comaj}$ 改为 $\operatorname{maj}$。事实上，令 $\tau_j=n+1-\sigma_{n+1-j}$，这个操作是对合，且 $j\in D(\tau)$ 当且仅当 $n-j\in D(\sigma)$。于是 $d(\tau)=d(\sigma)$ 且 $\operatorname{maj}(\tau)=\operatorname{comaj}(\sigma)$。把对合施加于整个和式，便在每个固定的下降次数内交换了两种权重。

例如 $n=3,m=1$。没有下降的排列只有 $123$，其贡献为 $P_{3,1}=1+q+q^2+q^3$，分别来自零个到三个一。一次下降的四个排列 $132,213,231,312$ 给主位置和 $2,1,2,1$。此时 $m-d=0$，所以贡献为 $2q+2q^2$。两次下降在二元字母表上没有合法的填值。两项相加为 $(1+q)^3$，与逐坐标赋值的结果相同。

在 $q=1$ 处取值，由[第三十章](30_hit_polynomials_and_staircase_eulerian_distribution.md)的下降次数分布，记 $A(n,k)$ 为恰有 $k$ 个下降的排列个数。将 $P_{n,L}(1)$ 化成普通二项式系数，得到

$$
(m+1)^n=\sum_{k=0}^{n-1}A(n,k)\binom{m+n-k}{n}.
$$

当 $k>m$ 时该项为零。左侧的幂次可拆成二项式基，区别各项的不是排列的值本身，而是有多少处被迫严格上升。

## 31.3 让字母表的大小也变成一个指标

定义

$$
E_n(z,q)=\sum_{\sigma\in\mathfrak S_n}z^{d(\sigma)}q^{\operatorname{maj}(\sigma)}.
$$

把等式按 $m$ 求和时，先令 $L=m-d(\sigma)$。要计算 $\sum_{L\ge0}P_{n,L}(q)z^L$，可把一列 $b$ 改写为非负间隙

$$
u_0=b_1,\quad u_j=b_{j+1}-b_j\ (1\le j<n),\quad u_n=L-b_n .
$$

反过来任取 $u_0,\dots,u_n\ge0$，便确定了 $L=\sum_j u_j$ 及相应非降序列；其中 $b_1+\cdots+b_n=\sum_{j=0}^{n-1}(n-j)u_j$。独立求各个间隙的几何级数，给出

$$
\sum_{L\ge0} P_{n,L}(q) z^L=\prod_{j=0}^n(1-zq^j)^{-1}.
$$

这是一条在 $\mathbb Z[q][[z]]$ 中的恒等式：每个分母的 $z$ 常数项是一，固定 $z$ 次数只涉及有限多个间隙选择。

**定理 31.1（带权 Eulerian 生成函数）。** 对 $n\ge1$，有

$$
\sum_{m\ge0}[m+1]_q^n z^m
=\frac{E_n(z,q)}{\prod_{j=0}^n(1-zq^j)} .
$$

**证明。** 在有限字母表恒等式中采用 $\operatorname{maj}$ 形式，乘 $z^m$ 后求和。固定各 $\sigma$，当 $m<d(\sigma)$ 时项为零；其余项的和是 $z^{d(\sigma)}q^{\operatorname{maj}(\sigma)}\sum_{L\ge0}P_{n,L}(q)z^L$。排列总数有限，合并各项后代入间隙公式，得到右侧。

若 $n=0$，以空字和空排列各计一次，$E_0(z,q)=1$，同一生成函数两端都为 $1/(1-z)$。对 $n\ge1$ 将 $q$ 设为一，再乘 $(1-z)^{n+1}$ 并取 $z^k$ 的系数，得到

$$
A(n,k)=\sum_{j=0}^k(-1)^j\binom{n+1}{j}(k+1-j)^n,\qquad 0\le k<n .
$$

这条有限差分从幂值直接恢复下降分布；它没有用到排列最大元素的插入递推。下一章回到那个递推，用它考察计数多项式的负根。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1** 对字 $(2,0,2,1)$，给出排序后的位置排列、$a$、$b$、下降集合与两个下降位置和。核对权重差；若这一个例子中两个位置和恰好相同，再找一个能区分它们的字。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2** 不用排列插入递推，按幂的有限差分公式计算 $A(5,2)$。再取 $m=2,n=3$，用普通 Worpitzky 恒等式把 $3^3$ 写成三项之和。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3** 若要求字中 $n$ 个字母互异，设 $m+1\ge n$。证明固定任一排序排列后，带权填值总和为 $q^{n(n-1)/2}\left[\begin{smallmatrix}m+1\\n\end{smallmatrix}\right]_q$，并写出所有互异字的带权总和。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4** 在定理 31.1 里令 $q=-1$。对 $n\ge1$，求多项式 $E_n(z,-1)$ 的因式分解，并核对 $n=3$ 时一次项系数。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5** 对 $n\ge1$，证明在 Laurent 多项式环中有

$$
E_n(z,q)=z^{n-1}q^{n(n-1)/2}E_n(z^{-1},q^{-1}).
$$

明确写出实现两项统计量同时变为补数的排列变换。

</div>
