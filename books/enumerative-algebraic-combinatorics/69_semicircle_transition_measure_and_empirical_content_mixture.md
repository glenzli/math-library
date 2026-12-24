# 第六十九章　半圆转移测度与全格内容分布：两种测度为什么不一样

上一章得到两个确定的矩序列：新增格内容除以 $\sqrt n$ 的条件矩趋于 Catalan 数，而从当前图全部格中均匀抽一个格时，其内容除以 $\sqrt n$ 的偶阶矩则多一个因子 $1/(m+1)$。要将这两列矩变成真正的概率极限，需要识别其对应分布，并论证随机测度的矩收敛可以推出对任意有界连续函数的积分收敛。第一种测度的极限是半圆分布；第二种测度则是不同尺度半圆分布的均匀混合。它们都描述 Plancherel 增长，但第一种看的是当前边界上下一次生成什么内容，第二种看的是过去到现在全部格子的内容，故不能用同一种密度替代。

## 69.1 半圆分布的矩计算

定义标准半圆概率测度 $\sigma$ 的密度为
$$
 \sigma(dx)=\frac1{2\pi}\sqrt{4-x^2}\,
                \mathbf 1_{[-2,2]}(x)\,dx.
$$
它积分为一，因为分子的积分是半径二的半圆面积 $2\pi$。密度关于零对称，所以奇阶矩全为零。记 $s_{2m}=\int x^{2m}\sigma(dx)$。对 $m\ge1$，使用
$(4-x^2)^{3/2}$ 的导数为 $-3x\sqrt{4-x^2}$，在 $[-2,2]$ 上分部积分：
$$
\begin{aligned}
 s_{2m}
 &=\frac{2m-1}{3}\frac1{2\pi}
      \int_{-2}^2 x^{2m-2}(4-x^2)^{3/2}\,dx\\
 &=\frac{2m-1}{3}(4s_{2m-2}-s_{2m}).
\end{aligned}
$$
边界项为零，因为 $(4-x^2)^{3/2}$ 在两个端点均为零。整理得到
$$
 s_{2m}=\frac{2(2m-1)}{m+1}s_{2m-2}.
$$
由 $s_0=1$，可知 $s_{2m}=\frac1{m+1}\binom{2m}{m}$，即 Catalan 数。这恰是上一章的新增格归一化条件矩极限。

## 69.2 随机测度的矩如何推出弱收敛

令 $\mu_n$ 为给定当前杨图 $\lambda^{(n)}$ 后，下一格内容除以 $\sqrt n$ 的条件分布（$n\ge1$）。按边界转移测度，它是一个随机的有限点质量测度
$$
 \mu_n=\sum_{a\in\mathcal A(\lambda^{(n)})}
                  p_{\lambda^{(n)}}(a)\,\delta_{a/\sqrt n}.
$$
由上一章，对每个非负整数 $d$，有
$$
 \int x^d\,\mu_n(dx)=B_d(n)\xrightarrow{L^2}\int x^d\,\sigma(dx).
$$
特别地，上述矩也在概率中收敛。这里不能直接用有限个低阶矩声称分布已确定，所需的是全部固定阶矩及对远尾的控制。下面给出一个适用于本例的一般论证。

**引理。** 设随机概率测度 $\nu_n$ 的每个非负整数阶矩均在概率中收敛到某固定概率测度 $\nu$ 的对应矩，且 $\nu$ 支持在有限区间 $[-K,K]$。则对每个有界连续函数 $f:\mathbb R\to\mathbb R$，
$$
 \int f\,d\nu_n\xrightarrow{\mathrm P}\int f\,d\nu.
$$

**证明。** 任取精度 $\varepsilon>0$，先选固定 $R>\max(K,1)$。由 Weierstrass 多项式逼近定理，存在一实多项式 $p$ 使其在 $[-R,R]$ 上与 $f$ 的绝对误差小于 $\varepsilon$。设 $D$ 是 $p$ 的次数，则在 $|x|>R$ 上有 $|f(x)|+|p(x)|\le C|x|^D$（允许 $D=0$），常数 $C$ 固定。

选任意满足 $2h>D$ 的偶数阶 $2h$。在区间外，
$$
 \int_{|x|>R}(|f|+|p|)\,d\nu_n
 \le C R^{D-2h}\int|x|^{2h}\,d\nu_n .
$$
目标测度的此矩至多 $K^{2h}$。由于该矩在概率中收敛，固定 $h$ 后，以趋于一的概率有
$\int|x|^{2h}d\nu_n\le K^{2h}+1$。
可先将 $h$ 选得足够大，因为 $K/R<1$，使 $CR^{D-2h}(K^{2h}+1)<\varepsilon$。此后令 $n\to\infty$，即可得到区间外误差以趋于一的概率小于 $\varepsilon$。区间内误差也小于 $\varepsilon$，而 $\nu$ 本身没有区间外质量。多项式积分 $\int p\,d\nu_n$ 是固定有限阶矩的线性组合，故在概率中趋于 $\int p\,d\nu$。三项合并便得所需结论。证毕。

应用该引理于 $\nu_n=\mu_n,\nu=\sigma$，得到转移测度在概率意义下弱收敛于半圆测度。进一步，对无条件的新增内容 $X_{n+1}/\sqrt n$，其有界连续函数期望就是 $\mathbb E\int f\,d\mu_n$，而该随机积分有统一上界 $\|f\|_\infty$ 并在概率中趋于常数 $\int f\,d\sigma$，故其期望亦收敛于该常数。这证明
$$
 X_{n+1}/\sqrt n\xrightarrow{\mathrm d}\sigma,
$$
且条件测度的收敛比只陈述无条件分布收敛更强。

## 69.3 全部格子内容：均匀尺度半圆混合

现在定义另一随机概率测度，当前杨图全格内容均匀测度
$$
 \eta_n=\frac1n\sum_{(i,j)\in\lambda^{(n)}}
                       \delta_{(j-i)/\sqrt n}.
$$
它的 $d$ 阶矩恰等于上一章的全格归一化幂和 $R_d(n)$。由[内容矩归纳](68_plancherel_content_moment_induction_and_catalan_limits.md)，极限偶阶矩为
$$
 r_{2m}=\frac{1}{m+1}\cdot
         \frac1{m+1}\binom{2m}{m},
 \qquad r_{2m+1}=0.
$$

取一个独立于半圆变量 $S\sim\sigma$ 的均匀随机变量 $U\sim\operatorname{Unif}[0,1]$，定义 $Z=\sqrt U\,S$。它支持在 $[-2,2]$ 上，奇阶矩为零；偶阶矩由独立性给
$$
 \mathbb E Z^{2m}=\mathbb E U^m\,\mathbb E S^{2m}
 =\frac1{m+1}\cdot\frac1{m+1}\binom{2m}{m}.
$$
因此全格内容矩极限恰是这个均匀尺度混合分布的矩。应用上一节引理，得到 $\eta_n$ 在概率意义下弱收敛于 $Z$ 的分布。

这一个分布还可以直接写出密度。给定 $U=u>0$，$\sqrt u\,S$ 的密度为
$$
 \frac1{2\pi u}\sqrt{4u-x^2}\,\mathbf1_{[-2\sqrt u,2\sqrt u]}(x).
$$
对 $u\in[0,1]$ 积分，当 $|x|<2$ 时有
$$
 \frac{d\mathcal L(Z)}{dx}
 =\int_{x^2/4}^1\frac{\sqrt{4u-x^2}}{2\pi u}\,du .
$$
若 $x\ne0$，置 $y=\sqrt{4u-x^2}$，则 $du=y\,dy/2$，从而
$$
 \frac{d\mathcal L(Z)}{dx}
 =\frac1\pi\int_0^{\sqrt{4-x^2}}\frac{y^2}{y^2+x^2}\,dy
 =\frac1\pi\left(
 \sqrt{4-x^2}-|x|\arctan\frac{\sqrt{4-x^2}}{|x|}\right).
$$
在 $x=0$ 处连续延拓为 $2/\pi$，在区间外为零。它与半圆密度不同，且其二阶矩为 $1/2$，而半圆分布的二阶矩为一。从增长过程看，全格均匀测度把不同加入时刻的内容统计在当前最终尺度上混合，而一步转移测度只看当前边界处的下一步概率。

## 习题

<div data-mb-exercise="ch69-ex01">

利用半圆密度的分部积分公式，逐次算出其二、四、六阶矩，并与 Catalan 数比较。

</div>

<div data-mb-exercise="ch69-ex02">

在一般随机测度引理的证明中，为什么必须在选定逼近多项式之后再选足够高的偶阶矩？写出区间外多项式尾部的估计并解释 $K<R$ 的作用。

</div>

<div data-mb-exercise="ch69-ex03">

设 $U$ 在 $[0,1]$ 均匀，$S\sim\sigma$ 与 $U$ 独立。计算 $Z=\sqrt U\,S$ 的二、四、六阶矩，与半圆分布对应矩比较。

</div>

<div data-mb-exercise="ch69-ex04">

从混合密度的积分式出发，直接计算在 $x=0$ 处的密度值，并证明其在 $x\to2^-$ 时趋于零。

</div>

<div data-mb-exercise="ch69-ex05">

解释为何条件转移测度 $\mu_n$ 在概率意义下弱收敛到确定测度 $\sigma$，能够推出无条件新增内容的依分布收敛。要求对任意有界连续 $f$ 写出条件期望恒等式及取期望的理由。

</div>
