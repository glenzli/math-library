# 第一百四十六章　Jacobi 系综的精确归一化：Rodrigues 多项式与 Selberg 乘积

前面已经从矩阵比值导出 Jacobi 类型的谱分布，并在经典紧群的随机正角度中看到类似权。为了进一步计算端点行列式的任意实次矩，仅有联合密度的形式还不够，必须精确知道归一化常数如何随权的参数变化。本章从 Rodrigues 多项式构造出首一正交基的范数，再通过 Vandermonde 展开得到指数为二的 Selberg 积分乘积。证明只依赖有限维正交多项式及 Beta 积分。

## 146.1　两个端点参数和 Rodrigues 公式

固定 $\alpha,\beta>-1$，定义 $w(t)=t^\alpha(1-t)^\beta$，$0<t<1$。对整数 $j\ge0$，记
$$
A_j(t)=t^{j+\alpha}(1-t)^{j+\beta},\qquad
R_j(t)=\frac1{w(t)}\frac{d^j}{dt^j}A_j(t).
$$
这里 $R_0=1$。对实数 $a$ 和整数 $k\ge0$，记下降积 $(a)_{\underline{k}}=a(a-1)\cdots(a-k+1)$，空积为一。

**引理 146.1（Jacobi 首一多项式及首系数）。** $R_j$ 是次数恰为 $j$ 的实多项式，首项为 $(-1)^j L_jt^j$，其中
$$
L_0=1,\qquad L_j=(2j+\alpha+\beta)_{\underline j}>0\quad(j\ge1).
\tag{146.1}
$$
所以 $p_j=(-1)^jR_j/L_j$ 为关于 $w(t)dt$ 的首一正交多项式。

**证明。** 对 $A_j$ 做 Leibniz 展开，设有 $k$ 次微分作用在 $t^{j+\alpha}$，剩余 $j-k$ 次作用在 $(1-t)^{j+\beta}$，除以 $w$ 后得到
$$
R_j(t)=\sum_{k=0}^j\binom jk (j+\alpha)_{\underline k}(j+\beta)_{\underline{j-k}}(-1)^{j-k}t^{j-k}(1-t)^k .
$$
每一项都是次数至多 $j$ 的多项式，最高次项的符号均为 $(-1)^j$。系数求和等于 $(2j+\alpha+\beta)_{\underline j}$，因为下降积的 Vandermonde 恒等式
$$
\sum_{k=0}^j\binom jk a_{\underline k}b_{\underline{j-k}}=(a+b)_{\underline j}
$$
可由 $(1+x)^a(1+x)^b=(1+x)^{a+b}$ 在零点的 $j$ 阶 Taylor 系数得到。对 $j\ge1$，$L_j$ 的最小因子为 $j+\alpha+\beta+1>0$，故首项非零。

正交性来自分部积分。取任意次数小于 $j$ 的多项式 $q$，在 $\int_0^1 q R_j wdt=\int_0^1 q A_j^{(j)}dt$ 中作 $j$ 次分部积分，得到 $(-1)^j\int q^{(j)}A_jdt=0$。为说明端点步骤合法，可先在 $[\varepsilon,1-\varepsilon]$ 上操作；$A_j$ 的每个小于 $j$ 阶导数在左端最坏阶为 $t^{j+\alpha-\ell}$，右端类似，$\ell<j$ 时指数至少 $1+\alpha>0$ 或 $1+\beta>0$，所以所有边界项趋零。各最终积分绝对收敛，因为 $\alpha,\beta>-1$。故首一化后得到正交多项式。证毕。

## 146.2　范数与配分函数的消去

记平方范数 $h_j=\int_0^1p_j(t)^2 w(t)dt$，且 $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$ 为 Beta 函数。

**定理 146.2（首一 Jacobi 多项式范数）。** 对所有 $j\ge0$，
$$
h_j=\frac{j!}{L_j} B(j+\alpha+1,j+\beta+1).
\tag{146.2}
$$
这里 $j=0$ 的约定 $L_0=1$ 允许 $\alpha+\beta$ 的所有合法值，无需对 $\Gamma(\alpha+\beta+1)$ 单独定义。

**证明。** 由 Rodrigues 公式，
$$
h_j=\frac{(-1)^j}{L_j}\int_0^1 p_j(t)A_j^{(j)}(t)dt
=\frac1{L_j}\int_0^1 p_j^{(j)}(t) A_j(t)dt.
$$
边界项的消失已在引理 146.1 验证。由于 $p_j$ 首一，$p_j^{(j)}=j!$，最后积分为给定 Beta 函数，故得 (146.2)。$j=0$ 时直接积分同样成立。证毕。

定义 $n$ 个点（不排序）的 Jacobi 配分函数
$$
Z_n(\alpha,\beta)=\int_{(0,1)^n}\prod_{i<j}(t_i-t_j)^2\prod_i t_i^\alpha(1-t_i)^\beta\,dt_i.
$$
因为 Vandermonde 平方非负且在有界立方体上有界，积分在原参数条件下有限；在内部互异点附近严格正，因此归一化不会为零。

**定理 146.3（指数二的 Selberg 配分乘积）。** 对 $n\ge1$、$\alpha,\beta>-1$，
$$
Z_n(\alpha,\beta)=\prod_{j=0}^{n-1}
\frac{\Gamma(j+\alpha+1)\Gamma(j+\beta+1)\Gamma(j+2)}{\Gamma(n+j+\alpha+\beta+1)}.
\tag{146.3}
$$

**证明。** 按第 132 章的正交多项式系综配分函数证明，两个 Vandermonde 行列式的幂列都可换为 $p_j$，展开后逐变量积分只留下匹配排列，故 $Z_n=n!\prod_{j=0}^{n-1}h_j$。将 (146.2) 代入，并在 $j\ge1$ 使用
$$
L_j=\frac{\Gamma(2j+\alpha+\beta+1)}{\Gamma(j+\alpha+\beta+1)}
$$
（其 Gamma 参数在 $j\ge1$ 时严格正）。为了避免奇异的零阶 Gamma 比，令 $A=\alpha+\beta+2>0$，单独保留 $h_0=B(\alpha+1,\beta+1)$。除掉每个范数中的 $j!\Gamma(j+\alpha+1)\Gamma(j+\beta+1)$ 后，各 Gamma 因子总乘积为
$$
\frac1{\Gamma(A)}\prod_{j=1}^{n-1}\frac{\Gamma(A+j-1)}{\Gamma(A+2j-1)\Gamma(A+2j)}
=\left[\prod_{k=n-1}^{2n-2}\Gamma(A+k)\right]^{-1}.
$$
因为分母下标为 $0,1,\ldots,2n-2$，分子恰消去 $0,\ldots,n-2$。又 $n!\prod_{j=0}^{n-1}j!=\prod_{j=0}^{n-1}(j+1)!=\prod_{j=0}^{n-1}\Gamma(j+2)$，代回得到 (146.3)；$n=1$ 同样由空乘积约定成立。证毕。

这就是 Selberg 积分对于 Vandermonde 平方（指数二）的情形。本章没有宣称证明任意实 Vandermonde 幂的配分公式，因为一般幂次不能用两个正交多项式行列式的展开代替。

## 146.3　平移参数即计算端点幂矩

令 $t_i$ 遵从上述归一化 Jacobi 系综，定义两个正随机量 $D_0=\prod_i t_i$、$D_1=\prod_i(1-t_i)$，它们也是具有这些特征值的矩阵的两个端点行列式。由于谱密度绝对连续，$D_0,D_1>0$ 几乎必然，因而实负次幂在定义上没有歧义。

**推论 146.4（双端 Mellin 变换及精确可积区）。** 对实数 $s,r$，$\mathbb E D_0^sD_1^r<\infty$ 当且仅当 $\alpha+s>-1$ 且 $\beta+r>-1$。在此区域，
$$
\mathbb E D_0^sD_1^r=\frac{Z_n(\alpha+s,\beta+r)}{Z_n(\alpha,\beta)}
=\prod_{j=0}^{n-1}
\frac{\Gamma(j+\alpha+s+1)\Gamma(j+\beta+r+1)\Gamma(n+j+\alpha+\beta+1)}
{\Gamma(j+\alpha+1)\Gamma(j+\beta+1)\Gamma(n+j+\alpha+\beta+s+r+1)}.
\tag{146.4}
$$

**证明。** 乘以两个端点幂后，正好把积分密度中的两个权参数替换为 $\alpha+s$、$\beta+r$，这在两者皆大于负一时是一个新的有限 Jacobi 积分，代入 (146.3) 得乘积。其必要性也可直接证明：若 $\alpha+s\le-1$，固定其余 $n-1$ 个点在内部互不相交、彼此有正距离的紧子区间中，仅让第一个点 $t_1$ 逼近零。缩小其变化区间以和其余子区间保持正距离后，所有 Vandermonde 因子及其他点的权均有严格正下界，第一个点的 $(1-t_1)^{\beta+r}$ 也有正下界，于是积分至少为常数倍 $\int_0^\delta t_1^{\alpha+s}dt_1=\infty$。$\beta+r\le-1$ 的情形让 $t_1$ 逼近一同理。$n=1$ 时不需固定其他点，证明完全一样。因此可积区域精确。证毕。

若一个端点有更强的排斥权（例如原参数 $\alpha$ 正且较大），它允许的负矩就更多，但不能无限推广。两端负矩共同存在时各自需要满足阈值，并不因为两个端点相距较远而自动扩张。在下一章中，我们将对经典紧群的正角度作余弦变元换元，把这一公式变成完整或去掉确定性根的特征多项式端点矩。

## 习题

[查看本章题解](SOLUTIONS.md#第一百四十六章)

<div data-mb-exercise="ch146-ex01">

**习题 146.1。** 直接计算 $R_1(t)$、$L_1$ 与 $p_1(t)$，并从 Beta 积分核对 $p_1$ 和常数正交。

</div>

<div data-mb-exercise="ch146-ex02">

**习题 146.2。** 在 $\alpha=\beta=0$ 时，求 $p_2(t)$、$h_2$，分别用 Rodrigues 公式和 (146.2) 核对。

</div>

<div data-mb-exercise="ch146-ex03">

**习题 146.3。** 对 $n=2,\alpha=\beta=0$，直接积分计算 $Z_2$，并用 (146.3) 核对。解释有序谱区域 $t_1<t_2$ 的积分值。

</div>

<div data-mb-exercise="ch146-ex04">

**习题 146.4。** 利用 (146.4) 及 Gamma 递推，求任意 $n,\alpha,\beta$ 的 $\mathbb E D_0$ 以及 $\mathbb E D_1$。当 $\alpha=\beta=0,n=2$ 时核对直接积分结果。

</div>

<div data-mb-exercise="ch146-ex05">

**习题 146.5。** 取 $\alpha=-1/2,\beta=1/2$，判断 $\mathbb E D_0^{-1/2}D_1^{-1/2}$、$\mathbb E D_0^{-1/4}D_1^{-1}$ 是否有限。对第二个矩，在 $n=1$ 时给出 Beta 函数比值。

</div>
