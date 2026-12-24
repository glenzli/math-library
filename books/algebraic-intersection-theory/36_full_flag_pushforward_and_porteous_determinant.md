# 第三十六章　把核空间的完整旗逐层推回：Porteous 行列式的系数公式

第三十四、三十五章分别计算了选择一条核线和一个核平面的退化循环。现在将核平面的两条线替换为任意长度的旗：每增加一条线，都在已经选过的子丛之外取一条商线。逐层的 Segre 类修正会排列成一个 Vandermonde 因子，所有符号由此自然产生。我们先证明纯粹的旗丛推前公式，再将其应用于 Grassmann 丛的最高 Chern 类；是否能够把结果认作原退化概形的基本类，将留给下一章仔细检查。

## 36.1　逐层射影丛的 Laurent 系数提取

在代数闭域上的光滑纯维代数簇 $X$ 上，令 $E$ 为秩 $e$ 的向量丛，取 $1\le r\le e$。记 $Y_r=\operatorname{Fl}_X(1,2,\ldots,r;E)$ 为逐步选子空间的旗丛。记子丛为
$$
 0=S_0\subset S_1\subset\cdots\subset S_r\subset E,
 \qquad \operatorname{rank}S_i=i,
$$
令 $L_i=S_i/S_{i-1}$、$\xi_i=c_1(L_i^\vee)$。第 $i$ 步投影 $\pi_i:Y_i\to Y_{i-1}$ 是在 $E/S_{i-1}$ 中选一条线的射影丛，纤维维数 $e-i$，而 $\xi_i$ 是它的相对超平面类。

写总 Chern 与 Segre 级数为
$$
 c(E;t)=\sum_{k=0}^e c_k(E)t^k,\qquad
 s(E;t)=c(E;t)^{-1}=\sum_{k\ge0}s_k(E)t^k,
$$
并令负指标的 Segre、Chern 系数为零。由射影线丛推前公式 (34.1)，若 $P(z)$ 是有限多项式、系数来自 $Y_{i-1}$，则
$$
 (\pi_i)_*P(\xi_i)=
 [z^{e-i}]\left(P(z)s(E/S_{i-1};z^{-1})\right).
 \tag{36.1}
$$
此处方括号表示取相应 Laurent 幂的系数；尽管级数允许任意大的负幂，因 $P$ 次数有限，提取一个固定系数只用有限项。底空间的类始终以拉回理解。

由 $0\to S_{i-1}\to E\to E/S_{i-1}\to0$ 和旗的线丛过滤，得到
$$
 s(E/S_{i-1};z^{-1})
 =s(E;z^{-1})\prod_{j<i}(1-\xi_j z^{-1})
 =z^{-(i-1)}s(E;z^{-1})\prod_{j<i}(z-\xi_j).
 \tag{36.2}
$$

**定理 36.1（任意长度旗的系数推前）。** 对任意以 $X$ 的 Chow 类为系数的多项式 $P$，记 $p:Y_r\to X$，有
$$
 p_*P(\xi_1,\ldots,\xi_r)=
 [z_1^{e-1}\cdots z_r^{e-1}]
 \left(P(z_1,\ldots,z_r)
       \prod_{i<j}(z_j-z_i)\prod_{i=1}^r s(E;z_i^{-1})\right).
 \tag{36.3}
$$

**证明。** 先对最后一层 $\pi_r$ 用 (36.1)；由 (36.2)，将因子 $z_r^{-(r-1)}$ 移入所要求的系数幂，就把提取幂 $e-r$ 改为 $e-1$。新出现的因子恰为 $s(E;z_r^{-1})\prod_{j<r}(z_r-\xi_j)$。现在处理 $\pi_{r-1}$，它用同一方法在 $z_{r-1}$ 上提取 $e-1$，并添上与它之前各 $\xi_j$ 的线性差。已有的 $z_r$ 与 Segre 系数都视为形式系数；对某一目标幂只涉及有限项，所以系数提取与其余有限多项式运算可以交换。重复至 $\pi_1$，每对 $i<j$ 恰添一次 $z_j-z_i$，每个变量恰添一次 Segre 级数，并统一提取 $e-1$ 次幂，即 (36.3)。整个推导不要求实际把 $E$ 分裂为线丛。$\square$

当 $r=2$ 时 Vandermonde 因子为 $z_2-z_1$，正是第三十五章两个推前修正项相减的来源。更重要的是，式 (36.3) 的乘积结构可以直接转成行列式。

## 36.2　从完整旗回到 Grassmann 丛

令 $G=\operatorname{Gr}_X(r,E)$，投影为 $g:G\to X$，秩 $r$ 重言子丛为 $S$。旗丛由忘掉中间子空间给 $q:Y_r\to G$。在 $G$ 上看，$q$ 的纤维是 $S$ 的完整旗。每一步选择商线时纤维维数 $r-i$，其相对超平面最高次推前为一。因此
$$
 q_*\left(\prod_{i=1}^r\xi_i^{r-i}\right)=1 .
 \tag{36.4}
$$
证明可从最后一条线开始逐层推回：最后一步从秩一丛选线，纤维为点；倒数第二步是秩二丛的射影直线，推前 $\xi_{r-1}$ 为一；依此逐项消去剩余最高次。它解释了为什么从 $G$ 拉到旗丛的类不能仅仅作 $p_*$，还必须乘上这一纤维顶次类。

再令 $F$ 为秩 $f$ 向量丛，假定 $f\ge e$。记 $\rho=f-e+r$，并定义虚丛 Chern 系列
$$
 c(F-E;t)=\frac{c(F;t)}{c(E;t)}
        =\sum_{k\ge0}d_k t^k,\qquad d_k=c_k(F-E).
$$
约定 $d_0=1$、$d_k=0$ 当 $k<0$。在 $G$ 上考虑 $S^\vee\otimes g^*F$，秩为 $rf$。拉到旗丛后，短正合列的 Chern 乘法给
$$
 q^*c_{rf}(S^\vee\otimes g^*F)=\prod_{i=1}^r C_F(\xi_i),
 \qquad C_F(z)=\sum_{k=0}^f c_k(F)z^{f-k}.
$$
这里最后的公式来自线丛张量的 Chern 根平移，亦可由分裂原理直接核对。由投影公式与 (36.4)，其推前等于 $p_*\prod_i\xi_i^{r-i}C_F(\xi_i)$。

**定理 36.2（一般核空间最高 Chern 类推前）。** 在上述条件下，
$$
 g_*c_{rf}(S^\vee\otimes g^*F)
   =\det\big(d_{\rho-i+j}\big)_{1\le i,j\le r}
 \quad\text{于 }\operatorname{CH}^{r\rho}(X).
 \tag{36.5}
$$

**证明。** 在 (36.3) 中代入 $\prod_i z_i^{r-i}C_F(z_i)$。因为 $C_F(z_i)=z_i^f c(F;z_i^{-1})$，和 Segre 因子的乘积就是 $\prod_i z_i^{f+r-i}c(F-E;z_i^{-1})$。另一方面 Vandermonde 恒等式为
$$
 \prod_{i<j}(z_j-z_i)=\det(z_i^{j-1})_{i,j=1}^r .
$$
在该行列式的展开中，每行变量 $z_i$ 只出现在自己行；系数提取可以逐行进行。第 $i$ 行第 $j$ 列的相应 Laurent 项为
$$
 [z_i^{e-1}]\left(z_i^{f+r-i+j-1}
          \sum_{k\ge0}d_k z_i^{-k}\right)
     =d_{\rho-i+j}.
$$
故所得系数为这些项组成的行列式。$G$ 的相对维数是 $r(e-r)$，所以推前后的余维是 $rf-r(e-r)=r\rho$，与行列式每一项总次数一致。$\square$

这是一般的 Chern 行列式计算，不要求存在任何退化概形，也不要求任何截面正则。令 $\rho=f-e+1,r=1$ 时恢复第三十四章公式；取 $r=2$ 时恢复第三十五章 $d_\rho^2-d_{\rho-1}d_{\rho+1}$。实际的 Thom–Porteous 退化循环公式还需要适当的几何条件；见 [Fulton, Intersection Theory，第十四章](https://doi.org/10.1007/978-1-4612-1700-8_5)。下一章会明确哪些条件足以使这一最高 Chern 类推前等于基本循环。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 令 $r=1$，在 (36.3) 中用 $P(z)=C_F(z)$，无需行列式直接得到 $d_{f-e+1}$，并解释其 Chow 余维。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 令 $e=r=f=3$，$E$ 为平凡丛，$F=\mathcal O(1)^3$。分别用 (36.5) 及 $G=X$ 上的最高 Chern 类直接计算结果（记 $H=c_1(\mathcal O(1))$）。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 取 $e=4,f=5,r=3$，$E=\mathcal O(-1)^4,F=\mathcal O^5$。展开 (36.5) 的三个行列式行，计算推前类的系数，并与 $\mathbf P^3\times\mathbf P^4$ 的 Segre 嵌入次数核对。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 将 $E,F$ 同时张量同一个线丛 $M$，证明 (36.5) 的行列式类在这个变换下保持不变。注意一般不能声称 $c(F-E)$ 的各系数都不变。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 对任意 $1\le r\le e$，用 (36.3) 直接计算旗丛上 $\prod_i\xi_i^{e-i}$ 的推前，说明为何只有 Vandermonde 的一个单项式和所有 Segre 常数项有贡献。

</div>
