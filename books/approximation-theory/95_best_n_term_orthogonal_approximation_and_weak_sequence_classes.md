# 第九十五章 正交基的最佳 N 项逼近与弱序列空间

前几章主要研究固定的线性信息及指定频率空间中的逼近。若每个输入都允许选择不同的基函数，结果不再属于某个事先确定的低维子空间，最适合的系数可以随输入变化。本章从 Hilbert 空间的正交基开始，准确计算这种最佳项数误差，证明其衰减与弱序列空间的等价关系，并分析何时仅知道整体平方可和不足以保证任何幂次逼近速率。

## 95.1 最佳项数与正交投影

设 $\mathcal H$ 为具有可数正交规范基 $(e_j)_{j\ge1}$ 的实或复 Hilbert 空间，采用 $c_j=\langle f,e_j\rangle$ 的线性第一变量约定。对于 $N\ge1$ 定义
$$
\sigma_N(f)=\inf_{\substack{\Lambda\subset\mathbb N\\|\Lambda|\le N}}\ \inf_{(a_j)_{j\in\Lambda}}
\left\|f-\sum_{j\in\Lambda}a_je_j\right\| .
$$
对于固定 $\Lambda$，由正交性，
$$
\left\|f-\sum_{j\in\Lambda}a_je_j\right\|^2
=\sum_{j\notin\Lambda}|c_j|^2+\sum_{j\in\Lambda}|c_j-a_j|^2.
$$
因此给定支撑时最佳系数为 $a_j=c_j$，误差平方等于未选能量。设 $c_k^*$ 为 $(|c_j|)$ 的非增重排。严格地说，若非零系数无限多，由 $\ell^2$ 可和性，每个正阈值以上只有有限项；因而每一步都能取剩余最大项，并枚举全部非零项。若只有有限个非零项，则余下重排填零。最大项出现多个相同值时，可任意选择其中的编号。

**定理。** 对每个 $f\in\mathcal H$，最佳 $N$ 项误差为
$$
\sigma_N(f)=\left(\sum_{k>N}(c_k^*)^2\right)^{1/2}.
$$
证明：对任意大小至多 $N$ 的支撑 $\Lambda$，其中系数平方之和不超过前 $N$ 个重排系数的平方和；否则把未选的大系数换入，或直接按各选中系数的有序排名比较，即得矛盾。取实际最大的 $N$ 项则达到此上界。因此未选能量最小值就是所述尾和。证毕。

这是一种非线性逼近，即使每个选定子空间上的操作都是线性正交投影，也不能把选择最大系数本身理解为固定线性算子。

## 95.2 Stechkin 型上界与弱序列空间

对 $0<p<2$ 定义
$$
\|c\|_{p,\infty}=\sup_{k\ge1}k^{1/p}c_k^*.
$$
它是弱 $\ell^p$ 的准范数，而不是一般意义下的 Hilbert 范数。若 $\|c\|_{p,\infty}=A<\infty$，则 $c_k^*\le A k^{-1/p}$，因 $2/p>1$，
$$
\begin{aligned}
\sigma_N^2
&\le A^2\sum_{k>N}k^{-2/p}
\le A^2\int_N^\infty x^{-2/p}dx
=\frac{p}{2-p}A^2N^{1-2/p},\\
\sigma_N&\le\sqrt{\frac{p}{2-p}}\ A N^{-(1/p-1/2)}.
\end{aligned}
$$
若 $c\in\ell^p$，则 $k(c_k^*)^p\le\sum_{\ell\le k}(c_\ell^*)^p\le\|c\|_p^p$，所以弱准范数至多为 $\ell^p$ 准范数。这个估计不依赖维数或某一特殊基，只依赖正交性和系数的稀疏程度。

指数不能提高：取 $c_k=k^{-1/p}$，是 $\ell^2$ 序列，且弱准范数等于 $1$。用反向积分夹逼
$$
\int_{N+1}^\infty x^{-2/p}dx\le\sum_{k>N}k^{-2/p}\le\int_N^\infty x^{-2/p}dx,
$$
得到 $\sigma_N\sim\sqrt{p/(2-p)}\,N^{-(1/p-1/2)}$；上界中的统一系数在弱准范数单位球上也是最佳的，因为该例的归一化误差趋于它。

## 95.3 逆定理：从逼近速率恢复稀疏性

给定 $s>0$，取 $p=(s+1/2)^{-1}\in(0,2)$。定义
$$
\mathcal A^s(f)=\|f\|+\sup_{N\ge1}N^s\sigma_N(f).
$$
上一节证明 $\mathcal A^s(f)\le C_s\|c\|_{p,\infty}$（平方可和范数部分同样由 $\sum k^{-2/p}<\infty$ 控制）。反过来令 $B=\sup N^s\sigma_N(f)$。对于任意 $k\ge2$，选 $N=\lfloor k/2\rfloor$，由尾误差公式和非增性，
$$
(k-N)(c_k^*)^2\le\sum_{\ell=N+1}^k(c_\ell^*)^2\le\sigma_N(f)^2\le B^2 N^{-2s}.
$$
因为 $k-N\ge k/2$ 且 $N\ge k/3$，有
$$
c_k^*\le\sqrt2\,3^s B\,k^{-s-1/2}.
$$
单独用 $c_1^*\le\|f\|$ 处理 $k=1$，故 $\|c\|_{p,\infty}\le C'_s\mathcal A^s(f)$。两向合起来说明具有幂率 $N^{-s}$ 的最佳项数逼近类，严格对应指定正交基下的弱 $\ell^p$ 系数空间。这里必须包括头部系数或 $\|f\|$：例如 $f=Ae_1$ 的全部 $\sigma_N$（$N\ge1$）均为零，但弱准范数可任意大。

还可以用计数函数 $M(t)=\#\{j:|c_j|>t\}$，$t>0$，刻画同一空间：
$$
\|c\|_{p,\infty}=\sup_{t>0} tM(t)^{1/p}.
$$
证明一向是 $M(t)=k>0$ 时 $c_k^*>t$，故 $tk^{1/p}\le A$。另一向，对 $c_k^*>0$，取 $t<c_k^*$ 并从下方趋于 $c_k^*$，此时 $M(t)\ge k$，故 $k^{1/p}c_k^*\le\sup_t t M(t)^{1/p}$。零系数不影响上确界。

## 95.4 硬阈值与逼近代价

固定 $\lambda>0$，考虑目标
$$
\mathcal J_\lambda(g)=\|f-g\|^2+\lambda^2\#\operatorname{supp}_e g,
$$
其中 $g$ 遍历有限基展开。每个坐标若不选贡献 $|c_j|^2$，若选择最佳系数 $c_j$ 则贡献 $\lambda^2$。因此最小值为
$$
\inf_g\mathcal J_\lambda(g)=\sum_{j\ge1}\min(|c_j|^2,\lambda^2).
$$
最优选择保留所有 $|c_j|>\lambda$、丢弃 $|c_j|<\lambda$，等号处任选。由于 $\ell^2$ 性，阈值以上（包括等于正阈值）的项有限；所以最小值实际达到。这便是硬阈值规则，既是稀疏约束的自然实现，也给一个不同的代价参数。

若只知道 $c\in\ell^2$，则 $\sigma_N\to0$，但不能保证固定正幂次。例如取从 $k=2$ 开始的非增系数 $c_k=1/(\sqrt k\log k)$，并任意令首项不小于第二项。平方可和来自积分 $\int_2^\infty dx/(x(\log x)^2)<\infty$；而相同积分夹逼给 $\sigma_N^2\sim1/\log N$（$N\to\infty$），比任意负幂慢。另一方面，若 $f$ 仅由一个未知基向量构成，最佳一项误差为零，无论该向量编号多大。下一章将把这种差别具体用于 Haar 函数系的有界变差逼近。

## 习题

<div data-mb-exercise="ch95-ex01">

严格证明最佳支撑内系数唯一、最佳支撑由最大系数选择，并说明无限序列重排的存在性与相等系数的处理。

</div>
<div data-mb-exercise="ch95-ex02">

建立弱 $\ell^p$ 的 Stechkin 型上界，证明指数和统一系数在该单位球上最佳。

</div>
<div data-mb-exercise="ch95-ex03">

证明由 $\sup N^s\sigma_N<\infty$ 推出弱 $\ell^p$ 的逆定理，并验证计数函数的等价准范数。

</div>
<div data-mb-exercise="ch95-ex04">

逐坐标求解带支撑代价 $\mathcal J_\lambda$ 的全局最小值，讨论阈值处的不唯一性及有限支撑。

</div>
<div data-mb-exercise="ch95-ex05">

构造平方可和但最佳项数误差比任意负幂慢的例子，明确证明其误差量级；再证明对全部单位基向量，一个固定有限维子空间不能一致达到小于 $1$ 的误差上界。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
