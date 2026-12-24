# 第二十六章　曲面 Riemann–Roch 与完全交的 Hilbert 多项式

上一章介绍了 Todd 类与 Hirzebruch–Riemann–Roch 定理，并将射影空间上线丛的全纯 Euler 特征化为一个剩余系数恒等式。对于复曲面，这一工具给出了除数自交和典范类之间的二次公式；对于一般射影完全交，第二十三章的切丛和法丛正合列又可将 Todd 被积项化成射影空间中的系数，最终得到显式交错二项式。我们将在同一章验证曲面公式、完全交多项式及若干典型实例，并区分适用于所有整数扭转的 Euler 特征与只有在充分正扭转时才直接等于截面空间维数的 Hilbert 函数。

## 26.1　复曲面上的线丛 Riemann–Roch

设 $X$ 为光滑复射影曲面，$L$ 为线丛，记 $D=c_1(L)\in H^2(X;\mathbb Z)$，$K_X$ 为典范线丛的第一 Chern 类。由切丛行列式的对偶定义，$K_X=-c_1(T_X)$。以下积类均评价于 $[X]$，用点积记交数。

**定理 26.1（曲面线丛公式）。** 在 HRR 假设下，
$$
\chi(X,L)=\chi(X,\mathcal O_X)+
\frac{D\cdot(D-K_X)}2.
\tag{26.1}
$$
其中
$$
\chi(X,\mathcal O_X)=\frac{K_X^2+c_2(T_X)[X]}{12}.
\tag{26.2}
$$

**证明。** Chern 特征截断为 $e^D=1+D+D^2/2$，Todd 类截断为 $1+c_1/2+(c_1^2+c_2)/12$。相乘后次数四部分恰为
$$
\frac{D^2}{2}+\frac{Dc_1}{2}+\frac{c_1^2+c_2}{12}.
$$
代入 HRR 并使用 $c_1(T_X)=-K_X$，最后一项是平凡结构层的全纯 Euler 特征，得到两式。证毕。

特别 $D\cdot(D-K_X)$ 必为偶数。这一整性来自两边的全纯 Euler 特征均为整数，不是交形式任意选取矩阵后自动成立的形式等式。

**例 26.2（双射影直线）。** 设 $X=\mathbb{CP}^1\times\mathbb{CP}^1$，两个因子的正生成元为 $h_1,h_2$，满足 $h_1^2=h_2^2=0$，$\int_Xh_1h_2=1$。切丛是两个因子切线丛的外拉回直和，故 $c_1=2h_1+2h_2$、$c_2=4h_1h_2$，所以 $\chi(\mathcal O_X)=(8+4)/12=1$。对 $L=\mathcal O(a,b)$，有 $D=ah_1+bh_2$、$D^2=2ab$、$Dc_1=2a+2b$，于是
$$
\chi(X,\mathcal O(a,b))=1+ab+a+b=(a+1)(b+1).
\tag{26.3}
$$
该式对一切整数 $a,b$ 成立，不要求两个次数均非负。

## 26.2　射影完全交的 Todd 计算

设 $X\subset\mathbb{CP}^{N}$ 为由次数 $d_1,\ldots,d_r>0$ 的齐次方程横截定义的光滑完全交，复维数 $n=N-r\ge0$。记 $h$ 为 $\mathcal O(1)$ 第一 Chern 类及其限制。由第二十三章切丛与法丛正合列及射影 Euler 正合列，虚切丛为
$$
[T_X]=(N+1)[\mathcal O(1)|_X]-[\mathcal O_X]
-\sum_{j=1}^r[\mathcal O(d_j)|_X],
\tag{26.4}
$$
且 $\int_Xh^n=\prod_j d_j$。记 $Q(h)=h/(1-e^{-h})$。

**定理 26.3（完全交线丛 Euler 多项式）。** 对任意整数 $k$，有
$$
\chi(X,\mathcal O_X(k))
=\sum_{J\subseteq\{1,\ldots,r\}}(-1)^{|J|}
\binom{N+k-\sum_{j\in J}d_j}{N}.
\tag{26.5}
$$

**证明。** 根据 (26.4)、Todd 类乘法和 HRR，
$$
\chi=\left(\prod_{j=1}^r d_j\right)
[h^{N-r}]\ e^{kh} Q(h)^{N+1}\prod_{j=1}^rQ(d_jh)^{-1}.
\tag{26.6}
$$
利用 $d_jh\,Q(d_jh)^{-1}=1-e^{-d_jh}$，把左侧系数次数提高 $r$，可改写为
$$
\chi=[h^N]\ e^{kh} Q(h)^{N+1}
\prod_{j=1}^r(1-e^{-d_jh}).
$$
展开乘积，每个子集 $J$ 给指数 $e^{(k-\sum_{j\in J}d_j)h}$ 及符号 $(-1)^{|J|}$。对每一项使用定理 25.5 的射影系数恒等式，正得到 (26.5)。该运算在截断形式幂级数内进行，适用于一切整数扭转。证毕。

注意每项是次数 $N$ 的二项式多项式，而交错相加后次数降为 $n$。可直接由 (26.6) 看到：$e^{kh}$ 的 $h^j$ 系数为 $k^j/j!$，其余 Todd 乘积不依赖 $k$，且常数项一，故当 $n>0$ 时最高次项为
$$
\frac{d_1\cdots d_r}{n!}k^n.
\tag{26.7}
$$
当 $n=0$ 时公式就是常数 $\prod_jd_j$，完全交为有限点集，结果与点数一致。因此系数不仅给出 Euler 特征，还直接读出完全交的次数。

## 26.3　Koszul 正合列的交叉核对

另一种计算 (26.5) 的方法是使用方程的 Koszul 分解。横截的正则序列在局部生成完全交理想，因此有经典的 Koszul 正合层复形（这里作为标准代数几何输入）：
$$
0\to\mathcal O(-\textstyle\sum_jd_j)\to\cdots
\to\bigoplus_j\mathcal O(-d_j)\to\mathcal O\to i_*\mathcal O_X\to0.
\tag{26.8}
$$
其中第 $l$ 个外幂项为所有 $|J|=l$ 的 $\mathcal O(-\sum_{j\in J}d_j)$ 的直和。张量任意线丛 $\mathcal O(k)$ 保持正合。有限正合层复形的全纯 Euler 特征满足交错加法：拆成长短正合列后，逐个使用层上同调长正合列的维数交错和为零。闭嵌入的推前保留层上同调，因此得到
$$
\chi(X,\mathcal O_X(k))
=\sum_J (-1)^{|J|}
\chi(\mathbb{CP}^{N},\mathcal O(k-\sum_{j\in J}d_j)).
$$
再使用 (25.10)，得到与 Todd 类计算完全相同的 (26.5)。

两条推导使用不同的输入：HRR 所给的特征类计算及局部正则序列所给的 Koszul 分解。它们在这里形成很实用的独立交叉核对，尤其能发现完全交的次数、指数或交错符号误用。

## 26.4　几个标准完全交

**例 26.4（四次曲面）。** 在 $\mathbb{CP}^3$ 中取光滑四次曲面 $X$，$N=3,r=1,d_1=4$。由总 Chern 类 $(1+h)^4/(1+4h)$ 得 $c_1=0,c_2=6h^2$，且 $\int h^2=4$，故 $\int c_2=24$。曲面 Riemann–Roch 给 $\chi(\mathcal O_X)=2$。对 $\mathcal O_X(k)$，$D=kh$，$D^2=4k^2$，故
$$
\chi(X,\mathcal O_X(k))=2k^2+2.
\tag{26.9}
$$
另一方面 (26.5) 给 $\binom{k+3}{3}-\binom{k-1}{3}$，展开同样为 $2k^2+2$。

**例 26.5（二次与三次完全交曲面）。** 在 $\mathbb{CP}^4$ 中取光滑 $(2,3)$ 完全交，得到 $n=2$、度数六。总 Chern 类
$$
c(T_X)=\frac{(1+h)^5}{(1+2h)(1+3h)}
$$
截断为 $1+4h^2$（一次项抵消），所以 $\int c_2=24$、$c_1=0$。因此
$$
\chi(X,\mathcal O_X(k))=3k^2+2.
\tag{26.10}
$$
由 (26.5) 得四个二项式的组合
$$
\binom{k+4}{4}-\binom{k+2}{4}
-\binom{k+1}{4}+\binom{k-1}{4},
$$
与二次式 (26.10) 一致。这两个曲面都具有典范类零与结构层 Euler 特征二，但超平面类的自交分别为四和六，所以扭转 Euler 多项式的最高次系数不同。

**例 26.6（三次三维超曲面）。** 在 $\mathbb{CP}^4$ 的光滑三次超曲面，(26.5) 给
$$
\chi(X,\mathcal O_X(k))
=\binom{k+4}{4}-\binom{k+1}{4}
=\frac{(k+1)(k^2+2k+2)}2.
\tag{26.11}
$$
最高次系数 $1/2$ 等于度数三除以 $3!$。在 $k=0$ 时值一；总 Chern 类 $(1+h)^5/(1+3h)$ 给 $c_1=2h,c_2=4h^2$，且 $\int h^3=3$，故 $\int c_1c_2=24$，与 (25.9) 中 $\chi(\mathcal O_X)=1$ 也相合。

## 26.5　全纯 Euler 特征与 Hilbert 函数的范围

对光滑射影完全交，上述整数 $k$ 的公式总给 $\chi(X,\mathcal O_X(k))$。当 $k$ 充分大时，经典 Serre 消失定理（外部输入，要求 $\mathcal O_X(1)$ 为 ample）给所有 $i>0$ 的 $H^i(X,\mathcal O_X(k))=0$，这时
$$
\dim_{\mathbb C}H^0(X,\mathcal O_X(k))
=\chi(X,\mathcal O_X(k)).
$$
因此右侧多项式正是通常的 Hilbert 多项式。在任意较小或负的扭转次数，不能仅凭 Euler 特征把它当作截面数；高次上同调的贡献可能不可忽略。式 (26.5) 的意义是完整的整数扭转Euler 多项式，而不是对每个 $k$ 都断言高次上同调消失。

## 习题

<div data-mb-exercise="ch26-ex01" data-mb-answer="ch26-ex01-answer">

**习题 26.1。** 在双射影直线曲面上，计算 $\chi(\mathcal O(3,-2))$，并解释负值为何不矛盾。

</div>

<div data-mb-exercise="ch26-ex02" data-mb-answer="ch26-ex02-answer">

**习题 26.2。** 对四次曲面，计算 $k=0,1,2$ 时的全纯 Euler 特征，分别用曲面公式和二项式公式交叉验证。

</div>

<div data-mb-exercise="ch26-ex03" data-mb-answer="ch26-ex03-answer">

**习题 26.3。** 对 $\mathbb{CP}^3$ 的光滑二次曲面，应用 (26.5) 推出其 Hilbert 多项式为 $(k+1)^2$，并与双射影直线的对角线丛比较。

</div>

<div data-mb-exercise="ch26-ex04" data-mb-answer="ch26-ex04-answer">

**习题 26.4。** 对 $\mathbb{CP}^5$ 的光滑 $(2,2,3)$ 完全交，写出 (26.5) 的全部交错二项式项（合并相同次数），并求最高次系数。

</div>

<div data-mb-exercise="ch26-ex05" data-mb-answer="ch26-ex05-answer">

**习题 26.5。** 若 $\mathbb{CP}^3$ 中光滑曲面次数为 $d>0$，由 (26.5) 计算 $\chi(\mathcal O_X)$ 为 $d$ 的多项式，核对 $d=1,2,3,4$ 时的值。

</div>

[查看本章题解](SOLUTIONS.md#第二十六章)
