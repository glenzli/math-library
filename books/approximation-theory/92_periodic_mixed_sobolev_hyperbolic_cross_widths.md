# 第九十二章 周期混合 Sobolev 的双曲交叉与线性信息最优逼近

前几章主要研究求积，即用有限信息获得函数的一项积分读数。现在改为恢复整个周期函数，在 $L^2$ 范数中衡量误差。对于混合 Sobolev 空间，频谱不是普通 Euclidean 球，而是坐标权重乘积约束的“双曲交叉”。本章准确计算其格点数，进而确定任意线性测量下的最优信息误差；同时区分这种理想线性信息模型与现实点值采样的复杂度，避免从 Fourier 投影直接宣布点采样同阶。

## 92.1 周期加权 Fourier 椭球

令 $\mathbb T^d=(\mathbb R/\mathbb Z)^d$ 带归一化 Lebesgue 测度，定义周期复 Hilbert 空间

$$
H_{\boldsymbol r}=\left\{f\in L^2(\mathbb T^d):
\sum_{\boldsymbol k\in\mathbb Z^d}
|\widehat f(\boldsymbol k)|^2\,W_{\boldsymbol r}(\boldsymbol k)^2<\infty
\right\},
\qquad
W_{\boldsymbol r}(\boldsymbol k)=\prod_{i=1}^d(1+|k_i|)^{r_i}.
$$

令 $\|f\|_{H_{\boldsymbol r}}$ 为上述和的平方根，$\boldsymbol r$ 各分量严格正。这一权重与由 $(1+|2\pi k_i|^2)^{r_i/2}$ 构造的周期混合 Fourier 权重等价，常数仅依赖指标和维数。不要求 $r_i>1/2$，因为本章的基本信息是连续线性泛函而不是点值。

令 $s=\min_i r_i>0$，$\nu$ 为达到该最小值的方向数，并交换坐标使前 $\nu$ 个方向为临界方向。对 $T\ge1$，定义双曲交叉

$$
\Lambda(T)=\{\boldsymbol k:W_{\boldsymbol r}(\boldsymbol k)\le T\}.
$$

其格点有限，因为每个因子至少1且 $r_i>0$。目标是计算 $|\Lambda(T)|$ 的精确数量级，并据此找出 Fourier 基按权重排列后的最优截断。

## 92.2 二进计数与临界方向数

为区分坐标尺度，对非负整数 $l$ 令

$$
A_l=\{k\in\mathbb Z:2^l\le1+|k|<2^{l+1}\}.
$$

有 $|A_0|=1$、$|A_l|=2^{l+1}$ 当 $l\ge1$。因此一组矩形频带 $\prod_i A_{l_i}$ 的格点数在 $2^{|\boldsymbol l|_1}$ 和 $2^d2^{|\boldsymbol l|_1}$ 之间，而其中每个权重满足

$$
2^{\sum_i r_i l_i}\le W_{\boldsymbol r}(\boldsymbol k)<
2^{\sum_i r_i(l_i+1)}.
$$

于是定义

$$
S(L)=\sum_{\boldsymbol l\in\mathbb N_0^d:\,\sum_i r_i l_i\le L}
2^{|\boldsymbol l|_1};
$$

对足够大的 $T$ 有

$$
S(\log_2 T-\textstyle\sum_i r_i)\le|\Lambda(T)|
\le2^dS(\log_2T).
$$

我们只需估计 $S(L)$。先只看 $\nu$ 个临界方向：

$$
S_*(t)=\sum_{j=0}^{\lfloor t/s\rfloor}
2^j\binom{j+\nu-1}{\nu-1},\qquad t\ge0.
$$

令 $q=\lfloor t/s\rfloor$。下界取最后一项；上界把二项式系数统一放大到 $j=q$ 时的值，并用 $\sum_{j=0}^q2^j<2^{q+1}$。因此

$$
S_*(t)\asymp 2^{t/s}(1+t)^{\nu-1},
$$

常数只依赖 $s,\nu$。

对于非临界指标 $\boldsymbol v=(l_{\nu+1},\ldots,l_d)$，令 $L_{\boldsymbol v}=\sum_{i>\nu}r_i l_i$。则

$$
S(L)=\sum_{\boldsymbol v:\,L_{\boldsymbol v}\le L}
2^{\sum_{i>\nu}l_i}S_*(L-L_{\boldsymbol v}).
$$

取 $\boldsymbol v=0$ 给下界 $S(L)\ge S_*(L)$。由上界，

$$
\begin{aligned}
S(L)&\le C2^{L/s}(1+L)^{\nu-1}
\sum_{\boldsymbol v\ge0}2^{-\sum_{i>\nu}(r_i/s-1)l_i}\\
&=C2^{L/s}(1+L)^{\nu-1}
\prod_{i>\nu}(1-2^{-(r_i/s-1)})^{-1}.
\end{aligned}
$$

每个 $r_i/s-1>0$，所以几何乘积有限。若所有方向都临界，此乘积按空乘积解释为一。于是结合二进夹逼得到

$$
\boxed{|\Lambda(T)|\asymp T^{1/s}(1+\log T)^{\nu-1}}
$$

对 $T\ge1$ 都成立（有界范围内调整常数）。每个临界方向贡献一重组合计数的自由度，而非临界方向的附加尺度贡献几何可和尾。

## 92.3 Fourier 投影的精确最优误差

将 Fourier 指数按权重非减顺序排列，记为 $(\boldsymbol k_j)_{j\ge1}$，相同权重任意决胜。因为每个有界权重集有限，这种排列存在并包含所有指数。置 $w_j=W_{\boldsymbol r}(\boldsymbol k_j)$，$\sigma_j=1/w_j$。这些数是嵌入 $H_{\boldsymbol r}\hookrightarrow L^2$ 的奇异值：归一化的 $H_{\boldsymbol r}$ 基是 $\sigma_j e_{\boldsymbol k_j}$，其中 $e_{\boldsymbol k}(x)=e^{2\pi i\boldsymbol k\cdot x}$，在 $L^2$ 中这些像互相正交且范数为 $\sigma_j$。

定义使用至多 $n$ 个连续复线性泛函的信息算法：下一泛函可依赖之前的精确观测结果，最终输出可是任意 $L^2$ 元素，不要求算法本身线性。定义最坏误差

$$
a_n=\inf_A\sup_{\|f\|_{H_{\boldsymbol r}}\le1}\|f-A(f)\|_2.
$$

**定理（任意确定性线性信息的精确最优值）。**

$$
\boxed{a_n=\sigma_{n+1}.}
$$

**证明。** 上界由前 $n$ 个 Fourier 系数作为信息并输出正交投影 $P_nf$。由 Parseval，

$$
\|f-P_nf\|_2^2=\sum_{j>n}|\widehat f(\boldsymbol k_j)|^2
\le \sigma_{n+1}^2\|f\|_{H_{\boldsymbol r}}^2.
$$

下界对任意算法在零函数上运行，沿零值历史得到最多 $n$ 个固定线性泛函。将这些线性条件限制到 $(n+1)$ 维空间 $E=\operatorname{span}\{e_{\boldsymbol k_j}:1\le j\le n+1\}$，齐次方程存在非零解 $g\in E$。归一化使 $\|g\|_{H_{\boldsymbol r}}=1$。由于 $\|g\|_{H_{\boldsymbol r}}\le w_{n+1}\|g\|_2$，有 $\|g\|_2\ge\sigma_{n+1}$。算法在 $g,-g,0$ 上沿相同零值历史，故输出同一个元素 $h$。三角不等式给

$$
\max(\|g-h\|_2,\|-g-h\|_2)\ge\|g\|_2.
$$

得到所需下界。证明说明即使测量选择和恢复都可适应，在线性无噪信息假设下也不能打败奇异值截断。

对于真实值函数，可以将实 Fourier 系统改写成常数及每对相反非零频率的余弦、正弦归一化基。每对恰贡献两个实维数，权重相同，所以上述计数和最优值对相应的实线性观测同样适用。

## 92.4 由格点数量反解渐近速率

由于 $|\Lambda(T)|$ 是小于等于 $T$ 的权重数，第二节给出了 $w_j$ 的反函数数量级。令 $L_n=1+\log(n+1)$，考虑 $T_n=n^s/L_n^{s(\nu-1)}$（先取 $n$ 充分大）。由于

$$
\log T_n=s\log n-s(\nu-1)\log L_n,
$$

有 $1+\log T_n\asymp L_n$。于是 $T_n^{1/s}(1+\log T_n)^{\nu-1}\asymp n$。将 $T_n$ 乘固定的足够大或足够小的正常数可分别确保双曲交叉含至少 $n+1$ 个频率或至多 $n$ 个频率，这可由计数上下界及对每个固定比例 $c>0$ 的极限 $(1+\log(cT_n))/(1+\log T_n)\to1$ 直接验证。因此

$$
w_{n+1}\asymp n^s(1+\log n)^{-s(\nu-1)},\qquad
\boxed{a_n\asymp n^{-s}(1+\log n)^{s(\nu-1)}.}
$$

等价地，误差不超过 $\epsilon$ 所需的最优线性信息数量，对于足够小的 $\epsilon>0$，满足 $n(\epsilon)\asymp \epsilon^{-1/s}(1+\log(1/\epsilon))^{\nu-1}$。这是从整个函数的频谱自由度导出的复杂度，而非上一章仅一个积分读数的复杂度。

## 92.5 信息模型的适用边界

如果所有 $r_i>1/2$，则

$$
\sum_{\boldsymbol k}W_{\boldsymbol r}(\boldsymbol k)^{-2}
=\prod_i\sum_{k\in\mathbb Z}(1+|k|)^{-2r_i}<\infty.
$$

由 Cauchy–Schwarz，所有单位球函数具有一致绝对收敛的 Fourier 表示，并且每个点值是有界线性泛函。因而上述 $a_n$ 是任何基于至多 $n$ 个点值的确定性周期 $L^2$ 恢复算法的误差下界。

不过 $a_n$ 的上界使用的是恰好 $n$ 个线性积分读数 $\widehat f(\boldsymbol k_j)$，不是 $n$ 次点值观测。要为点值恢复得到匹配上界，还必须构造稳定的采样方案与重建规则；本定理本身并未给出这样的方案。如果某个 $r_i\le1/2$，点值一般不再连续：有限 Fourier 和 $f_T$ 取系数正比于 $W_{\boldsymbol r}^{-2}$ 于增大的有限频率集合并归一化到单位范数，即在原点有取值 $\sqrt{\sum W_{\boldsymbol r}^{-2}}$，沿适当集合趋于无穷。这说明本章允许任意正指标的线性信息理论不应无条件转用为点值算法。

## 习题

<div data-mb-exercise="ch92-ex01">

验证一维二进频带格点数及 $|\Lambda(T)|$ 与 $S(L)$ 的夹逼，解释为何不同的等价 Fourier 权重不改变最终数量级。

</div>
<div data-mb-exercise="ch92-ex02">

证明 $S_*(t)$ 的锐阶并使用非临界方向的几何和估计 $S(L)$。当 $\nu=1$ 或 $\nu=d$ 时分别写出结论。

</div>
<div data-mb-exercise="ch92-ex03">

证明 $a_n=\sigma_{n+1}$，尤其说明为何即使自适应线性测量加非线性恢复也不能减小这一最坏误差。实值情形如何处理？

</div>
<div data-mb-exercise="ch92-ex04">

对 $\boldsymbol r=(1,1,3)$ 和 $\boldsymbol r=(2,2,2)$ 分别给出 $|\Lambda(T)|$、$a_n$ 及精度 $\epsilon$ 所需的信息数数量级。

</div>
<div data-mb-exercise="ch92-ex05">

证明点值泛函在所有 $r_i>1/2$ 时连续；若 $r_1\le1/2$，构造仅沿第一坐标变化的 Fourier 多项式序列，它们的 $H_{\boldsymbol r}$ 范数为一、原点值趋无穷。对后一情况还能使用 Fourier 系数作为连续信息吗？

</div>

[本章习题解答](SOLUTIONS.md#第九十二章)
