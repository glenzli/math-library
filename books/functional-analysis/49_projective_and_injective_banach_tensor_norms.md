# 第四十九章　同一个分离变量的和，为何有两种大小

代数张量积为有限秩算子的分解提供了一种线性表示。射影张量范数刻画所有有限分解中各简单张量范数乘积之和的下确界，而内射张量范数通过单位对偶泛函的双线性取值定义。两个范数在简单张量上相同，但不存在适用于任意赋范空间及任意维数的统一反向比较常数。以下建立二者的基本性质及其算子表示，再计算典型赋范空间中的精确范数。

## 49.1　先固定张量，再改变它的分解

设 $X,Y$ 为实 Banach 空间。代数张量积 $X\otimes Y$ 由符号 $x\otimes y$ 线性生成，以两变量的双线性关系为定义关系。因而双线性映射 $b(x,y)$ 可唯一线性延拓到 $X\otimes Y$；同一张量通常具有不同的有限分解。对 $u\in X\otimes Y$ 定义
$$
 \begin{aligned}
 \pi(u)&=\inf_{u=\sum_j x_j\otimes y_j}
                   \sum_j\|x_j\|\|y_j\|,\\
 \varepsilon(u)&=\sup_{\substack{\|f\|_{X^*}\le1\\\|g\|_{Y^*}\le1}}
             \left|\sum_j f(x_j)g(y_j)\right| .
 \end{aligned}
\tag{49.1}
$$
第二行中的和与分解的选取无关，因为 $(x,y)\mapsto f(x)g(y)$ 是双线性映射。称它们分别为射影张量范数与内射张量范数。

**命题 49.1。** 两者都是范数，且
$$
 \varepsilon(u)\le\pi(u),\qquad
 \pi(x\otimes y)=\varepsilon(x\otimes y)=\|x\|\|y\|.
\tag{49.2}
$$

**证明。** 对任意有限分解考察第二式，每项绝对值不超过 $\|x_j\|\|y_j\|$；分别取上、下确界得第一个不等式。内射范数的齐次与三角不等式由取绝对值和上确界得到。若 $u\ne0$，在任一有限分解的第一因子所张成的空间中选取一组基，得到表示 $u=\sum_j x_j\otimes y_j$，其中 $x_j$ 线性无关，且有某个 $y_j\ne0$。保范延拓与该 $x_j$ 对应的坐标泛函，再取在该 $y_j$ 上非零的泛函，归一化后得到严格正的绝对值。因此 $\varepsilon$ 正定。对 $\pi$，由两个张量的任意有限分解拼接得三角不等式，缩放得到齐次，正定性由 $\varepsilon\le\pi$。最后，简单张量的单项分解给 $\pi(x\otimes y)$ 的上界，而 [Hahn–Banach](04_hahn_banach_real_extension.md) 可分别取在非零 $x,y$ 上达到范数的单位泛函，得到 $\varepsilon(x\otimes y)$ 的相应下界。零向量的情形由定义成立。$\square$

记完备化为 $X\widehat\otimes_\pi Y$ 与 $X\widehat\otimes_\varepsilon Y$。在射影完备化中，任意有界双线性形式 $b:X\times Y\to\mathbb R$ 对应一个连续线性泛函 $L_b$，而且范数恰等于 $\|b\|=\sup_{\|x\|,\|y\|\le1}|b(x,y)|$。确实，对任意有限分解，有 $|L_b(u)|\le\|b\|\sum_j\|x_j\|\|y_j\|$，取下确界即得有界性，进而可连续延拓至完备化；在简单张量上取上确界得反向不等式。反过来，线性泛函限制到单项张量，得到相同范数的有界双线性形式。由此可利用范数不超过一的双线性形式给出下界，并结合某个有限分解所得上界计算 $\pi$。

## 49.2　内射范数就是一张读数表给出的算子范数

对 $u=\sum_j x_j\otimes y_j$，定义线性映射
$$
 T_u:X^*\longrightarrow Y,\qquad T_u f=\sum_j f(x_j)y_j .
\tag{49.3}
$$
由值域范数的对偶表示，$\|T_u\|=\varepsilon(u)$。这同时证明有限张量到有限秩算子的对应是单射。完备化以后，$X\widehat\otimes_\varepsilon Y$ 等距地嵌入 $\mathcal L(X^*,Y)$ 中，像正是具有 (49.3) 所示形式的有限秩算子的范数闭包，因而由紧算子组成。当 $X$ 不反射时，一般不能断言每个有限秩算子 $X^*\to Y$ 都来自 (49.3)：此处的坐标泛函由 $x_j\in X$ 确定，而非由任意 $X^{**}$ 的元素。

由于 $\varepsilon\le\pi$，同一线性映射也可连续延拓至射影完备化。从有限张量到算子空间的单射性不能推出其射影完备化上的延拓仍为单射。下一章专门考察 $X^*\widehat\otimes_\pi X$ 到 $\mathcal L(X)$ 的典范映射，即将一阶张量的第一因子作用于 $X$ 中的输入，并证明这个映射的单射性等价于 $X$ 的逼近性质。

## 49.3　矩阵的最大奇异值与奇异值和

在有限维实 Hilbert 空间中用内积把 $X^*$ 等距识别为 $X$。设 $T_u$ 的非零奇异值为 $s_1,\ldots,s_r$，相应单位输入方向 $v_j$ 与输出方向 $w_j$ 分别构成正交归一向量组。由奇异值分解和 (49.3) 的单射性，
$$
 u=\sum_{j=1}^r s_j v_j\otimes w_j,\qquad
 \varepsilon(u)=\max_j s_j,\qquad
 \pi(u)=\sum_{j=1}^r s_j .
\tag{49.4}
$$
零算子的两个范数均为零。上述分解给出射影范数的上界；为证明反向界，取 $b(x,y)=\sum_j\langle x,v_j\rangle\langle y,w_j\rangle$，由 Cauchy–Schwarz 和两个正交投影的范数界知 $\|b\|\le1$。它在每个简单张量 $v_j\otimes w_j$ 上的取值为 $1$，从而得到下界为奇异值之和。最大奇异值的公式则直接来自算子范数。特别地，恒等矩阵对应的张量在 $n$ 维时 $\pi=n$ 而 $\varepsilon=1$，故两范数不存在统一的维数无关比较上界。

对于另一类赋范空间，令 $X=\ell^1_n$，利用标准基将任意张量写成 $u=\sum_{i=1}^n e_i\otimes y_i$，则
$$
 \pi(u)=\sum_{i=1}^n\|y_i\|.
\tag{49.5}
$$
该分解给出上界。对任意有限分解 $u=\sum_j x_j\otimes z_j$，利用坐标泛函逐项得到 $y_i=\sum_j (x_j)_i z_j$。因此 $\sum_i\|y_i\|\le\sum_j\|x_j\|_1\|z_j\|$；取下确界即得下界。此处的最小代价由第一因子的 $\ell^1$ 结构确定，不依赖内积或正交分解。

更一般的射影和内射张量积可参阅 [Ryan 的 Introduction to Tensor Products of Banach Spaces](https://link.springer.com/book/10.1007/978-1-4471-3903-4)。

## 习题

<div data-mb-exercise="ch49-ex01">

在实 Euclidean 空间 $X=Y=\mathbb R^2$ 的代数张量积 $X\otimes Y$ 中，计算 $3e_1\otimes e_1-2e_2\otimes e_2$ 的射影和内射张量范数。两个因子均取欧氏范数；给出一个范数不超过一的双线性形式，证明射影范数的下界。

</div>

<div data-mb-exercise="ch49-ex02">

取 $X=\ell^1_2$，$Y$ 为欧氏平面，$u=e_1\otimes(1,2)+e_2\otimes(-2,1)$。计算两种张量范数，说明为何 $X^*$ 的单位球不是欧氏圆盘。

</div>

<div data-mb-exercise="ch49-ex03">

给定有界线性算子 $A:X\to X'$、$B:Y\to Y'$。证明 $A\otimes B$ 关于两种范数均有算子范数上界 $\|A\|\|B\|$，并延至各自完备化。

</div>

<div data-mb-exercise="ch49-ex04">

设 $U\subseteq X$、$V\subseteq Y$ 是闭子空间，带继承范数。证明 $U\otimes V$ 的内射张量范数与视为 $X\otimes Y$ 后的内射范数相同。说明证明上确界反向不等式时如何应用泛函延拓定理。

</div>

<div data-mb-exercise="ch49-ex05">

在 $\ell^2\otimes\ell^2$ 中取 $u_N=\sum_{j=1}^N j^{-1} e_j\otimes e_j$。证明它在内射完备化中收敛、在射影范数下不是 Cauchy 列，并且所得对角算子不能由任何射影完备化中的张量表示。

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
