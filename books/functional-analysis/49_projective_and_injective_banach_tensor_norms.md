# 第四十九章　同一个分离变量的和，为何有两种大小

一个有限秩算子可以写成若干个「读出一个数，再把它乘到一个向量上」的片段。若关心最省的分解代价，会把各片段的大小加起来，再在所有写法中取最小值。若只关心算子能输出多大，则应该让输入自己尝试找一个最敏感的方向。对一个片段这两种办法相同；把许多正交方向合在一起，它们可以差出一个维数因子。为了区分这两种完备化，本章从有限张量开始，把范数与实际读数逐项对应起来。

## 49.1　先固定张量，再改变它的分解

设 $X,Y$ 为实 Banach 空间。代数张量积 $X\otimes Y$ 由符号 $x\otimes y$ 线性生成，只施加关于两变量的双线性关系。因而双线性映射 $b(x,y)$ 可唯一线性延拓到 $X\otimes Y$；不能把某一次分解里的项数当成张量自身的数据。对 $u\in X\otimes Y$ 定义
$$
 \begin{aligned}
 \pi(u)&=\inf_{u=\sum_j x_j\otimes y_j}
                   \sum_j\|x_j\|\|y_j\|,\\
 \varepsilon(u)&=\sup_{\substack{\|f\|_{X^*}\le1\\\|g\|_{Y^*}\le1}}
             \left|\sum_j f(x_j)g(y_j)\right| .
 \end{aligned}
\tag{49.1}
$$
第二行中的和与具体写法无关，因为 $(x,y)\mapsto f(x)g(y)$ 是双线性映射。称它们分别为射影张量范数与内射张量范数。

**命题 49.1。** 两者都是范数，且
$$
 \varepsilon(u)\le\pi(u),\qquad
 \pi(x\otimes y)=\varepsilon(x\otimes y)=\|x\|\|y\|.
\tag{49.2}
$$

**证明。** 将任意一份分解带入第二个式子，每项绝对值不超过 $\|x_j\|\|y_j\|$；取上下确界给第一个不等式。内射量的齐次与三角不等式由取绝对值和上确界得到。若 $u\ne0$，将第一份有限张成空间取基，得写法 $u=\sum_j x_j\otimes y_j$，其中 $x_j$ 线性无关，且有某个 $y_j\ne0$。延拓读出这个 $x_j$ 坐标的泛函，再取一个不消去该 $y_j$ 的泛函，归一化后给出正的读数。因此 $\varepsilon$ 正定。对 $\pi$，把两个任意分解并起来得三角不等式，缩放得到齐次，正定性由 $\varepsilon\le\pi$。最后，单项写法给 $\pi(x\otimes y)$ 的上界，而 [Hahn–Banach](04_hahn_banach_real_extension.md) 可分别取在非零 $x,y$ 上达到范数的单位泛函，给 $\varepsilon(x\otimes y)$ 的相同下界。零向量的情形由定义成立。$\square$

记完备化为 $X\widehat\otimes_\pi Y$ 与 $X\widehat\otimes_\varepsilon Y$。在第一个空间，任意有界双线性形式 $b:X\times Y\to\mathbb R$ 对应一个连续线性泛函 $L_b$，而且范数恰等于 $\|b\|=\sup_{\|x\|,\|y\|\le1}|b(x,y)|$。确实，逐份分解有 $|L_b(u)|\le\|b\|\sum_j\|x_j\|\|y_j\|$，取下确界可延至完备化；在单项张量上试读给反向不等式。反过来，线性泛函限制到单项张量，必给相同范数的有界双线性形式。由此特别得到一种证书：找一个范数不超过一的双线性形式，使其在张量上的读数达到预期下界，就能和某份分解的上界合起来算出 $\pi$。

## 49.2　内射范数就是一张读数表给出的算子范数

对 $u=\sum_j x_j\otimes y_j$，定义线性映射
$$
 T_u:X^*\longrightarrow Y,\qquad T_u f=\sum_j f(x_j)y_j .
\tag{49.3}
$$
由对每个输出取对偶范数，$\|T_u\|=\varepsilon(u)$。这同时证明有限张量到有限秩算子的这个实现不丢信息。完备化以后，$X\widehat\otimes_\varepsilon Y$ 等距地嵌入 $\mathcal L(X^*,Y)$ 中，像正是这些特殊有限秩算子的范数闭包，因而由紧算子组成。当 $X$ 不反射时，不能说每个有限秩算子 $X^*\to Y$ 都来自 (49.3)：读数这里是通过 $x_j\in X$ 给定的，不是任意 $X^{**}$ 的元素。

同时，因为 $\varepsilon\le\pi$，同一规则也连续定义在射影完备化上。从有限张量的单射性，不能直接推出这个较强范数完备化后到算子空间的映射还单射。下一章会用这个差别刻画什么空间能在紧集上一致逼近恒等算子。

## 49.3　矩阵的最大奇异值与奇异值和

在有限维实 Hilbert 空间中用内积把 $X^*$ 认作 $X$。设 $T_u$ 的非零奇异值为 $s_1,\ldots,s_r$，相应单位输入方向 $v_j$ 与输出方向 $w_j$ 分别正交。由奇异值分解和 (49.3) 的单射性，
$$
 u=\sum_{j=1}^r s_j v_j\otimes w_j,\qquad
 \varepsilon(u)=\max_j s_j,\qquad
 \pi(u)=\sum_{j=1}^r s_j .
\tag{49.4}
$$
零算子的两个范数均为零。第一份写法给射影范数的上界；做证书时，用 $b(x,y)=\sum_j\langle x,v_j\rangle\langle y,w_j\rangle$，由 Cauchy–Schwarz 和两个正交投影的范数界知 $\|b\|\le1$。它在每项 $v_j\otimes w_j$ 上给 $1$，因此下界也等于奇异值之和。最大奇异值的公式则直接来自算子范数。特别地，恒等矩阵对应的张量在 $n$ 维时 $\pi=n$ 而 $\varepsilon=1$，差距不可能由一个与维数无关的常数统一消掉。

再看一个非 Hilbert 例子：把 $X=\ell^1_n$，按标准基将任意张量写成 $u=\sum_{i=1}^n e_i\otimes y_i$，则
$$
 \pi(u)=\sum_{i=1}^n\|y_i\|.
\tag{49.5}
$$
这份写法给一侧。对任何别的写法 $u=\sum_j x_j\otimes z_j$，逐个用坐标读数得到 $y_i=\sum_j (x_j)_i z_j$。因此 $\sum_i\|y_i\|\le\sum_j\|x_j\|_1\|z_j\|$；取下确界给另一侧。这里最省的分解由第一变量的 $\ell^1$ 结构确定，不必正交化。

更一般的射影和内射张量积可参阅 [Ryan 的 Introduction to Tensor Products of Banach Spaces](https://link.springer.com/book/10.1007/978-1-4471-3903-4)。

## 习题

<div data-mb-exercise="ch49-ex01">

在 $\mathbb R^2\otimes\mathbb R^2$ 的欧氏范数下算出 $3e_1\otimes e_1-2e_2\otimes e_2$ 的两个张量范数。给出一个范数不超过一的双线性证书，解释为何两个系数不相消。

</div>

<div data-mb-exercise="ch49-ex02">

取 $X=\ell^1_2$，$Y$ 为欧氏平面，$u=e_1\otimes(1,2)+e_2\otimes(-2,1)$。直接求两范数，说明这里不能把 $X^*$ 的单位球当作欧氏圆盘。

</div>

<div data-mb-exercise="ch49-ex03">

给定有界线性算子 $A:X\to X'$、$B:Y\to Y'$。证明 $A\otimes B$ 关于两种范数均有算子范数上界 $\|A\|\|B\|$，并延至各自完备化。

</div>

<div data-mb-exercise="ch49-ex04">

设 $U\subseteq X$、$V\subseteq Y$ 是闭子空间，带继承范数。证明 $U\otimes V$ 的内射张量范数与视为 $X\otimes Y$ 后的内射范数相同。说明要让上确界相等，哪里用到了延拓而不只是限制。

</div>

<div data-mb-exercise="ch49-ex05">

在 $\ell^2\otimes\ell^2$ 中取 $u_N=\sum_{j=1}^N j^{-1} e_j\otimes e_j$。证明它在内射完备化中收敛、在射影范数下不是 Cauchy 列，并且所得对角算子不能由任何射影完备化中的张量表示。

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
