# 第二十九章　度数配对为何恰好给出特征系数的对数凹差

秩三拟阵的约化特征多项式只有三个系数，但系数之间本来没有明显的比较方式。上一章算出的 Chow 环提供了另一种坐标：把两个由闭集和定义的一次类做三种乘法，然后分别取度数，恰好把这三个数还原出来。中间一项的平方减去两端的乘积，从这组坐标看就是一串正平方。本章先把带一个正方向的内积算清，再用点对的计数把它接回特征多项式。

## 29.1　去掉一个正平方方向，剩下的都是负平方

沿用[第二十八章](28_rank_three_matroid_chow_ring_and_degree.md)的 $\alpha$、$y_\ell$、$h$ 和 $\deg$。定义一次部分上的双线性型 $B(v,w)=\deg(vw)$。式 (28.3) 给它在该基下的矩阵为 $\operatorname{diag}(1,-1,\ldots,-1)$。

**定理 29.1（秩三的 Lefschetz 与中间次数符号）。** 若 $\xi\in A^1(M)$ 满足 $B(\xi,\xi)>0$，则乘以 $\xi^2$ 将 $A^0(M)$ 同构到 $A^2(M)$。而在一次原始子空间
$$
 P_\xi=\ker\bigl(\xi\cdot:A^1(M)\longrightarrow A^2(M)\bigr)
$$
上，$B$ 负定。

**证明。** 因为 $A^2(M)=\mathbb Rh$ 且 $\xi^2=B(\xi,\xi)h$ 非零，第一项直接成立。写 $\xi=a\alpha+\sum_\ell b_\ell y_\ell$，以及 $v=c\alpha+\sum_\ell d_\ell y_\ell$。记 $b=(b_\ell)_\ell$，$d=(d_\ell)_\ell$，则 $a^2>\|b\|_2^2$，尤其 $a\ne0$。若 $v\in P_\xi$，有 $ac=b\cdot d$，由 Cauchy–Schwarz 得
$$
 B(v,v)=c^2-\|d\|_2^2
       \le\left(\frac{\|b\|_2^2}{a^2}-1\right)\|d\|_2^2.
\tag{29.1}
$$
只要 $v\ne0$，向量 $d$ 就非零：否则 $ac=0$ 也会迫使 $c=0$。所以右端严格为负。$\square$

在顶次数为二的环中，另一个 Lefschetz 同构只是一次部分的恒等映射。以上是这个具体实代数里的低秩结论，不声称所有正平方类都来自某个几何 ample 锥。

对任意 $\eta\in A^1(M)$，把它拆成沿 $\xi$ 的投影和正交部分：
$$
 \eta=\frac{B(\xi,\eta)}{B(\xi,\xi)}\,\xi+\eta_0,\qquad \eta_0\in P_\xi.
$$
由负定性，得到反向的 Cauchy–Schwarz 不等式
$$
 B(\xi,\eta)^2-B(\xi,\xi)B(\eta,\eta)
       =-B(\xi,\xi)B(\eta_0,\eta_0)\ge0,
\tag{29.2}
$$
且等号恰在 $\eta$ 是 $\xi$ 的标量倍数时成立。

## 29.2　约化特征多项式的三项是三个混合度数

令 $m_\ell=|\ell|$，$c_2=\sum_{\ell\in\mathcal L}(m_\ell-1)$。由[第七章](07_characteristic_polynomial_and_broken_circuits.md)的 Möbius 形式，$\chi_M(q)$ 的最高三项是 $q^3-nq^2+c_2q$：点的 Möbius 值为 $-1$，直线的下方只有空闭集与线上各点，所以直线的值是 $-(1-m_\ell)=m_\ell-1$。又因为 $\chi_M(1)=0$，从这三项可以直接除出
$$
 \bar\chi_M(q)=\frac{\chi_M(q)}{q-1}
              =q^2-(n-1)q+(c_2-n+1).
\tag{29.3}
$$
固定一个点 $e$。经过 $e$ 的直线把其余点分块，因此
$$
 c_2-n+1=\sum_{\ell\not\ni e}(m_\ell-1)>0.
\tag{29.4}
$$
严格不等号来自存在一条不经过 $e$ 的直线：一对能和 $e$ 组成基的点所确定的直线就行。

另定义一次类 $\beta$ 为不包含一个固定点 $e$ 的所有非空真闭集所对应的生成元之和。由 $\alpha=a_e$，它等于所有生成元之和减 $\alpha$，所以选择哪个点都一样。用 $x_e=\alpha-\sum_{\ell\ni e}y_\ell$ 消掉点变量，得到
$$
 \beta=(n-1)\alpha-\sum_{\ell\in\mathcal L}(m_\ell-1)y_\ell .
\tag{29.5}
$$

**定理 29.2（简单秩三的混合度数）。** 依次取 $\deg(\alpha^2),\deg(\alpha\beta),\deg(\beta^2)$，得到 $\bar\chi_M$ 的三个系数的绝对值 $1,n-1,c_2-n+1$。并且其对数凹差恰为
$$
 (n-1)^2-(c_2-n+1)
      =\sum_{\ell\in\mathcal L}(m_\ell-1)^2>0 .
\tag{29.6}
$$

**证明。** 前两个度数由乘法表直接给出。最后一个为 $(n-1)^2-\sum_\ell(m_\ell-1)^2$。每个有序异点对只在唯一一条直线上计数，因此
$$
 \sum_{\ell\in\mathcal L}m_\ell(m_\ell-1)=n(n-1).
\tag{29.7}
$$
每项拆成 $(m_\ell-1)^2+(m_\ell-1)$，所以平方和为 $n(n-1)-c_2$。代回得到 $\deg(\beta^2)=c_2-n+1$。$\alpha$ 是一个正平方类，$\beta$ 对它的正交部分恰为 (29.5) 中的直线项，(29.2) 给出 (29.6)；或直接由刚才的平方和计算。每条直线至少有两点，且至少有一条直线，因而不等式是严格的。$\square$

**例 29.3。** 在 Fano 平面的七个点上，每条直线三个点、每两个点恰经过一条线，所以有七条线。于是 $c_2=14$，$\bar\chi_M(q)=q^2-6q+8$。三个度数为 $1,6,8$，而对数凹差 $6^2-8=28$ 等于七条线各给的 $2^2$ 之和。这个计算只要点线表；不需要把 Fano 平面画入实射影平面。

一般秩的混合度数定理和 Hodge–Riemann 关系见 [Adiprasito、Huh 与 Katz](https://annals.math.princeton.edu/2018/188-2/p01)。本章证明的是给出显式二次配对的简单秩三情况；更高秩不能把中间次数统一化成这个一正多负的对角表。

## 习题

<div data-mb-exercise="ch29-ex01">

固定一条线 $\ell$，取 $\xi=2\alpha-y_\ell$。求 $B(\xi,\xi)$，并给出 $P_\xi$ 的一组正交基及其各个平方值。

</div>

<div data-mb-exercise="ch29-ex02">

对一致拟阵 $U_{3,n}$（$n\ge3$），从直线表直接计算约化特征多项式及对数凹差。

</div>

<div data-mb-exercise="ch29-ex03">

在一个简单秩三拟阵中，$n-1$ 个点共线，另一个点不在这条线上，$n\ge4$。计算 $c_2$、$\chi_M(q)$ 和对数凹差。用 (29.4) 再验证 $\bar\chi_M$ 的常数项。

</div>

<div data-mb-exercise="ch29-ex04">

证明 $\beta-(n-1)\alpha$ 属于 $P_\alpha$，并直接用它的平方度数解释对数凹为什么严格。计算其与 $y_\ell$ 的配对值。

</div>

<div data-mb-exercise="ch29-ex05">

固定直线 $\ell$，令 $\xi=2\alpha-y_\ell$，$\eta=3\alpha-2y_\ell$。写出 $\eta$ 的 $\xi$-正交分解，并验证 (29.2) 的差值。

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
