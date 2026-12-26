# 第一章　从生成元的乘积长度定义增长

多项式环 $k[x,y]$ 与自由代数 $k\langle x,y\rangle$ 都由两个元素生成。前者可以把 $xy$ 和 $yx$ 合成同一项，后者则有两个不同的基词。若一直数到长度 $n$，这一差异会使维数分别按多项式和指数增长。本章先定义累积维数，再证明即使换一组生成元，增长的幂次也不会改变。

## 1.1 用子空间记录所有短积

固定域 $k$，设 $A$ 是非零含幺结合 $k$-代数。若包含 $1$ 的有限维子空间 $V\subseteq A$ 所生成的子代数是 $A$，称 $V$ 为**生成子空间**。定义 $V^0=k1$，对 $n\ge1$，定义 $V^n$ 为所有 $n$ 个 $V$ 元素的乘积的 $k$-线性张成。因为 $1\in V$，长度小于 $n$ 的积可补 $1$，也属于 $V^n$。于是
$$
V^0\subseteq V^1\subseteq V^2\subseteq\cdots,\qquad
\bigcup_{n\ge0}V^n=A.
$$
每个 $V^n$ 有限维，因为只需用 $V$ 的一组有限基形成乘积。记 $g_V(n)=\dim_k V^n$。

**定义 1.1（Gelfand–Kirillov 维数）。** 对有限生成的 $A$，取一个生成子空间 $V$，定义
$$
\operatorname{GKdim}(A)=\limsup_{n\to\infty}
              \frac{\log g_V(n)}{\log n}.
\tag{1.1}
$$
分式只取 $n\ge2$。无穷大也是允许的取值。

**命题 1.2（换生成元只改变长度的常数倍）。** 若 $V,W$ 都是生成子空间，存在正整数 $a,b$，使
$$
V^n\subseteq W^{an},\qquad W^n\subseteq V^{bn}\quad(n\ge0).
\tag{1.2}
$$
定义 1.1 与 $V$ 的选择无关。

**证明。** $V$ 的有限组基各属于某个 $W^j$，取这些 $j$ 的最大值与 $1$ 的较大者为 $a$，就有 $V\subseteq W^a$。相乘得到第一个包含。换两者的位置得到第二个。由第一个包含，
$$
\frac{\log g_V(n)}{\log n}
\le
\frac{\log g_W(an)}{\log(an)}\frac{\log(an)}{\log n}.
$$
后一乘因子趋于 $1$，前一项的上极限至多为 $W$ 对应的式 (1.1)。若后者有限，就得到 $V$ 的值不大于 $W$ 的值。若后者无穷大，同一个不等式仍成立。反向比较给出相等。$\square$

**命题 1.3（大小变化的几个情形）。** 若 $A$ 有限维，则 $\operatorname{GKdim}(A)=0$。若 $A$ 无限维且有限生成，则 $\operatorname{GKdim}(A)\ge1$。若 $B$ 是 $A$ 的非零商代数，或是 $A$ 中有限生成的含幺 $k$-子代数，则 $\operatorname{GKdim}(B)\le\operatorname{GKdim}(A)$。

**证明。** 有限维时 $1\le g_V(n)\le\dim_k A$，从而式 (1.1) 为零。若任何一步 $V^n=V^{n+1}$，再乘 $V$ 可知此后所有项相同，故 $A$ 等于一个有限维项。对无限维 $A$，每一步严格增长，所以 $g_V(n)\ge 1+n$，给出下界。

非零商代数用 $\bar V$ 作生成子空间，$\bar V^n$ 是 $V^n$ 的像，所以其维数至多为 $g_V(n)$。含幺子代数 $B$ 则可取有限维生成子空间 $W\subseteq B$。利用 $W$ 的有限基选 $a$ 使 $W\subseteq V^a$，于是 $g_W(n)\le g_V(an)$，再按命题 1.2 的上极限比较即可。$\square$

## 1.2 两个基本计数

**例 1.4（交换多项式环）。** 对 $A=k[x_1,\ldots,x_d]$，取 $V$ 由 $1,x_1,\ldots,x_d$ 张成。$V^n$ 的基是 $\sum_i \alpha_i\le n$ 的单项式 $x_1^{\alpha_1}\cdots x_d^{\alpha_d}$。加入第 $d+1$ 个非负整数 $\alpha_{d+1}=n-\sum_{i=1}^d\alpha_i$，这等价于 $d+1$ 个非负整数之和为 $n$，所以
$$
g_V(n)=\binom{n+d}{d}.
$$
该二项式系数是关于 $n$ 的次数为 $d$、首系数为 $1/d!$ 的多项式。故 $\operatorname{GKdim}(A)=d$。若 $d=0$，代数为 $k$，计数为 $1$，结论仍成立。

**例 1.5（自由代数）。** 对 $A=k\langle x_1,\ldots,x_d\rangle$，同样取线性字母和 $1$ 作生成空间。长度为 $j$ 的每个词都是不同基元，有 $d^j$ 个，所以 $g_V(n)=1+d+\cdots+d^n$。若 $d\ge2$，其对数至少为 $n\log d$，除以 $\log n$ 趋于无穷。因此 $\operatorname{GKdim}(A)=+\infty$。

## 1.3 当两个增长都能用幂夹住

**命题 1.6（规则幂增长的张量积）。** 设 $A,B$ 是有限生成的非零含幺结合代数，生成子空间分别为 $V,W$。假定存在 $d,e\ge0$ 和正的常数，使对充分大的 $n$，$g_V(n)$ 被两个正的常数倍 $n^d$ 夹住，$g_W(n)$ 被两个正的常数倍 $n^e$ 夹住。则 $\operatorname{GKdim}(A\otimes_k B)=d+e$。

**证明。** 令 $U=V\otimes1+1\otimes W$，它包含单位且生成张量积。每个长度至多 $n$ 的积在两个坐标里都用至多 $n$ 个因子。反过来，可以先乘来自 $V\otimes1$ 的因子，再乘来自 $1\otimes W$ 的因子，凑成任意两个各至多 $\lfloor n/2\rfloor$ 次的积的张量。由线性张成得
$$
V^{\lfloor n/2\rfloor}\otimes W^{\lfloor n/2\rfloor}
\ \subseteq\ U^n\ \subseteq\ V^n\otimes W^n.
$$
有限维空间的张量积维数为两个维数之积，故右边维数不超过某个常数倍 $n^{d+e}$，左边维数不低于某个正的常数倍 $n^{d+e}$，这里用 $\lfloor n/2\rfloor\ge n/3$ 对 $n\ge2$ 成立。取对数并除以 $\log n$，两个界都趋于 $d+e$。$\square$

这给出在有双边幂界时的加法公式。后面会遇到直接计数的非交换代数，可以真实算出这两个界。

## 习题

[本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="gk-01-different-generators">

**1.1。** 在 $k[x]$ 中取 $V=\operatorname{span}_k(1,x)$、$W=\operatorname{span}_k(1,x,x^3)$。列出 $W^2$ 的幂基，给出式 (1.2) 的常数，并用维数夹逼求 $W$ 的增长幂次。

</div>

<div data-mb-exercise="gk-01-truncation">

**1.2。** 对整数 $\ell\ge1$，令 $A=k[x]/(x^\ell)$，记 $\bar x$ 为 $x$ 的像。对 $V=\operatorname{span}_k(1,\bar x)$ 写出 $g_V(n)$，并求 GK 维数。

</div>

<div data-mb-exercise="gk-01-commutative-quotient">

**1.3。** 在 $k\langle x,y\rangle$ 中加入关系 $yx=xy$。证明商代数同构于 $k[x,y]$，并用两个增长函数说明为什么商的维数界可以严格。

</div>

<div data-mb-exercise="gk-01-matrix-ring">

**1.4。** 对有限生成代数 $A$ 和正整数 $s$，证明 $\operatorname{GKdim}(M_s(A))=\operatorname{GKdim}(A)$。可用所有 $E_{ij}$ 与 $vI_s$（$v\in V$）张成一个生成子空间，给出它的 $n$ 次幂的维数上下界。

</div>

<div data-mb-exercise="gk-01-tensor-truncated">

**1.5。** 用命题 1.6 求 $k[x_1,x_2]\otimes_k k[t]/(t^5)$ 的 GK 维数。再按两个因子的单项式直接数一数，给出同样的增长幂次。

</div>
