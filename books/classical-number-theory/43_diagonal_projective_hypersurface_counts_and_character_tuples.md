# 第四十三章　从三变量到任意多个变量：对角射影方程的乘法特征标元组

Fermat 曲线的计数只用到了三变量的齐次方程。在更高维的对角射影方程中，每个变量仍由一个次幂映射分别提供加法振幅，但只有乘法特征标总积为平凡的组合才能在最终加法求和中存活。通过计数这类组合，可以得到一个完全显式的偏差界，而不是简单地将所有变量的所有可能特征标粗略相乘。另一方面，将 Jacobi 和推广到多个元素之和等于一，也能解释为什么这些存活项虽然最初写成 Gauss 和除以素数，却仍是整系数的单位根组合。这里将两种表达联系起来，为下一章的全扩域计数准备统一记号。

## 43.1 多元 Jacobi 和的总积平凡情形

设 $p$ 为奇素数，$\chi_1,\ldots,\chi_r$ 均为非平凡乘法特征标，仍在零处取值零。推广[两元 Jacobi 和](39_jacobi_sums_and_multiplicative_character_convolution.md)，定义
$$
 J(\chi_1,\ldots,\chi_r)
 =\sum_{x_1+\dots+x_r=1}\prod_{i=1}^r\chi_i(x_i).
$$
令 $\theta=\prod_i\chi_i$，并以 $C(t)$ 表示将约束之和改为 $t$ 后的同类求和。若 $t\ne0$，统一用 $x_i=t y_i$ 换元得 $C(t)=\theta(t)J$；而对所有 $t$ 求和等于 $\prod_i\sum_x\chi_i(x)=0$。

若 $\theta$ 非平凡，则 $\sum_{t\ne0}C(t)=0$，进而 $C(0)=0$。由 $\prod_i\tau(\chi_i)=\sum_t\psi(t)C(t)$ 得 $J=\prod_i\tau(\chi_i)/\tau(\theta)$。若 $\theta$ 平凡，情形不同：$C(t)$ 对非零 $t$ 都等于 $J$，故 $C(0)=-(p-1)J$。代回同一 Gauss 乘积并利用 $\sum_{t\ne0}\psi(t)=-1$，得到
$$
 J(\chi_1,\ldots,\chi_r)=-\frac1p\prod_i\tau(\chi_i)
 \quad(\theta=\mathbf1).
$$
从而这种 Jacobi 和的模为 $p^{r/2-1}$，且按原定义是整数个单位根之和。这个整除公式需要每个参数非平凡，不能直接照搬给含平凡参数的元组。

## 43.2 用加法正交性数射影超曲面

取 $r\ge3$、$m\ge2$ 且 $m\mid p-1$，以及非零系数 $a_1,\ldots,a_r$。研究射影空间中的对角方程
$$
 H:\ \sum_{i=1}^r a_i X_i^m=0.
$$
令 $\mathcal X_m$ 为阶整除 $m$ 的全部乘法特征标。对非零 $u$，由[次幂原像数](40_fermat_curve_point_counts_and_infinity_cancellation.md)分解以及 Gauss 和的缩放公式得
$$
 \sum_x\psi(ux^m)
 =1+\sum_{\chi\in\mathcal X_m}\bar\chi(u)\tau(\chi)
 =\sum_{\chi\in\mathcal X_m\setminus\{\mathbf1\}}\bar\chi(u)\tau(\chi).
$$
第二个等号中，平凡特征标的 Gauss 和为负一，恰与零原像贡献的一抵消。

定义指标集
$$
 \mathcal I_{r,m}=\{(\chi_1,\ldots,\chi_r):
 \chi_i\in\mathcal X_m\setminus\{\mathbf1\},\
 \prod_i\chi_i=\mathbf1\}.
$$
令 $A$ 为齐次方程在 $\mathbb F_p^r$ 中（包含全零向量）的解数。用加法正交性写为
$$
 A=\frac1p\sum_{s\in\mathbb F_p}
                 \prod_i\sum_{x_i}\psi(sa_i x_i^m).
$$
当 $s=0$，得到 $p^{r-1}$。其他项代入上述特征标展开；对非零 $s$ 求和时，积非平凡的特征标元组因为乘法正交性全部消失，积平凡的元组则每个贡献 $p-1$ 倍。因此
$$
 A=p^{r-1}+\frac{p-1}{p}\sum_{\boldsymbol\chi\in\mathcal I_{r,m}}
                       \prod_i\bar\chi_i(a_i)\tau(\chi_i).
$$
除去全零向量后，每个射影点对应 $p-1$ 个非零标量倍数。于是：

**定理。** 定义
$$
 \beta_{\boldsymbol\chi}=\frac1p\prod_i\bar\chi_i(a_i)\tau(\chi_i).
$$
则
$$
 \#H(\mathbb F_p)=1+p+\dots+p^{r-2}
                  +\sum_{\boldsymbol\chi\in\mathcal I_{r,m}}\beta_{\boldsymbol\chi},
 \qquad |\beta_{\boldsymbol\chi}|=p^{(r-2)/2}.
$$
模的结论来自每份非平凡 Gauss 和的模都为 $\sqrt p$。而第43.1节的多元 Jacobi 公式还说明这些 $\beta$ 都是整数个单位根的组合乘一个单位根，因此并没有真正的代数分母。

## 43.3 到底有多少个剩余项

将阶整除 $m$ 的乘法特征标群与 $\mathbb Z/m\mathbb Z$ 识别，令 $B_r=|\mathcal I_{r,m}|$，它正是 $r$ 个非零剩余类之和为零的有序元组数。任何前 $r-1$ 个非零类唯一决定最后一个类，但它在前面总和已经为零时不合法。因此
$$
 B_1=0,\qquad B_r=(m-1)^{r-1}-B_{r-1}.
$$
归纳解得
$$
 B_r=\frac{(m-1)^r+(-1)^r(m-1)}m.
$$
于是本章的点数偏差至多 $B_r p^{(r-2)/2}$。当 $r=3$ 时，$B_3=(m-1)(m-2)$，与前文的曲线计数一致。若 $m=2$，则 $B_r$ 在偶数 $r$ 时为一、奇数时为零：这个极端特例正表示二次型射影点数中只有一个修正项或完全没有修正项。所有系数非零且 $p\nmid m$ 时，若所有偏导同时为零，便会迫使每个齐次坐标为零；因此这里确为光滑对角超曲面，但偏差界是用本节的有限和独立得出的。

## 习题

<div data-mb-exercise="ch43-ex01">

在模七取 $m=3$，直接计算 $\sum_x\psi(x^3)$ 并将其写为 $\zeta$ 的表达式。再用两个非平凡三次特征标的 Gauss 和展开核对。

</div>

<div data-mb-exercise="ch43-ex02">

从递推直接计算 $B_2,B_3,B_4$，并验证 $B_3=(m-1)(m-2)$。为何 $B_3$ 对应之前 Fermat 曲线中的项数？

</div>

<div data-mb-exercise="ch43-ex03">

取 $r=4,m=2$。先令所有系数为一，再只将最后一个换成非平方元素 $d$。求两类射影二次曲面的底域点数。

</div>

<div data-mb-exercise="ch43-ex04">

若 $m=3,r=4$，直接按两个非平凡乘法特征标出现的次数计算 $B_4$，并写出射影点数的偏差界。

</div>

<div data-mb-exercise="ch43-ex05">

设模七的三次特征标为 $\chi$，考虑三元 Jacobi 和 $J(\chi,\chi,\chi)$。根据乘积平凡的公式说明其模为何为 $\sqrt7$，并解释为何不能误用乘积非平凡的公式。

</div>
