# 第九十四章 正稳定倾斜分布的 Edgeworth 型展开与鞍点密度修正

第92章利用全频 Fourier 主控得到了倾斜正稳定变量标准化密度的一致 Gaussian 局部极限。由于这里的 Laplace 指数为显式复幂，它的三、四阶展开还可以计算第一批非 Gaussian 修正项。本章证明一个具有统一余项的密度展开，再将其在倾斜均值处取值，给出第92章小值密度公式的下一阶相对修正。

## 94.1 小参数和复指数展开

固定 $\alpha\in(0,1)$，设 $\mathbb Ee^{-tX}=e^{-t^\alpha}$。沿用第92章的指数倾斜密度、均值 $m_t=\alpha t^{\alpha-1}$、方差 $\sigma_t^2=A t^{\alpha-2}$，其中 $A=\alpha(1-\alpha)$。令

$$
\varepsilon=t^{-\alpha/2},\qquad
b=\frac{2-\alpha}{6\sqrt A},\qquad
c=\frac{(2-\alpha)(3-\alpha)}{24A}.
$$

倾斜后标准化变量的特征函数 $\chi_t(u)$ 可表示为

$$
\chi_t(u)=\exp\{t^\alpha-(t-iu/\sigma_t)^\alpha-iu m_t/\sigma_t\}.
$$

将 $v=u/(t\sigma_t)=u\varepsilon/\sqrt A$ 代入，主支 $(1-iv)^\alpha$ 在 $|v|\le1/2$ 上 Taylor 展开到四次项，五次余项可统一界为 $C_\alpha |v|^5$。指数中的线性项由中心化抵消，得到（这里 $\log$ 指上述在零点为零的连续指数）

$$
\log\chi_t(u)=-u^2/2-i b u^3\varepsilon+c u^4\varepsilon^2
+O_\alpha(|u|^5\varepsilon^3).
$$

二次项即单位方差，三次项纯虚，四次项实系数为正。此展开单独只适用于频率 $|u|\varepsilon$ 小的范围；若希望密度反演后的统一余项，还须控制远频率。

## 94.2 带权 L1 误差与尾部

定义近似特征函数

$$
\chi_t^{\rm app}(u)=e^{-u^2/2}
\left[1-i b u^3\varepsilon+
\left(cu^4-\tfrac12 b^2u^6\right)\varepsilon^2\right].
$$

选择频率阈值 $R_\varepsilon=\varepsilon^{-1/10}$。在 $|u|\le R_\varepsilon$，有 $\varepsilon |u|^3\le\varepsilon^{7/10}$、$\varepsilon^2|u|^4\le\varepsilon^{8/5}$、$\varepsilon^3|u|^5\le\varepsilon^{5/2}$，所以指数中除二次项外的部分整体小。写其为 $a_1+a_2+R$，其中 $a_1=-ibu^3\varepsilon$、$a_2=cu^4\varepsilon^2$、$|R|\le C|u|^5\varepsilon^3$。利用复指数的三阶余项估计

$$
|e^z-1-z-z^2/2|\le C|z|^3\quad(|z|\le1),
$$

并比较 $1+a_1+a_2+a_1^2/2$，得到

$$
|\chi_t(u)-\chi_t^{\rm app}(u)|
\le C_\alpha\varepsilon^3(1+|u|^{15})e^{-u^2/2}
$$

在此区间一致成立。例如交叉项 $a_1a_2$ 为 $\varepsilon^3$ 乘七次幂，$R$ 为 $\varepsilon^3$ 乘五次幂，其余二次及三次误差也可用上式较高的固定多项式控制。

当 $|u|>R_\varepsilon$，第92.2节给

$$
|\chi_t(u)|\le e^{-c_\alpha\min(u^2,|u|^\alpha)}.
$$

对任意固定整数 $k\ge0,M\ge1$，乘 $|u|^k$ 后的远端积分为 $O_{\alpha,k,M}(\varepsilon^M)$，因为对 $|u|>R_\varepsilon$，伸缩指数的半部分可抽出 $e^{-c_\alpha R_\varepsilon^\alpha/2}$，余下一半乘任意固定幂仍可积。近似函数的 Gaussian 尾同理。综上

$$
\int_\mathbb R (1+|u|^k)|\chi_t(u)-\chi_t^{\rm app}(u)|\,du
=O_{\alpha,k}(\varepsilon^3).
$$

因此这不是仅在固定频率点的形式展开，而是足以控制密度及固定阶导数反演的带权积分误差。

## 94.3 密度的 Hermite 展开

记 $\varphi(y)=(2\pi)^{-1/2}e^{-y^2/2}$ 和概率论 Hermite 多项式 $H_j(y)=(-1)^j\varphi^{(j)}(y)/\varphi(y)$。由 Fourier 逆变换，乘 $(-iu)^j$ 对应密度第 $j$ 阶导数，故近似密度为

$$
\begin{aligned}
p_t(y)
={}&\varphi(y)
+\varepsilon bH_3(y)\varphi(y)\\
&+\varepsilon^2\left[c H_4(y)+\frac{b^2}2 H_6(y)\right]\varphi(y)
+O_\alpha(\varepsilon^3).
\end{aligned}
$$

余项在整个实轴上的上确界具有所列界。特别 $H_3(y)=y^3-3y$、$H_4(y)=y^4-6y^2+3$、$H_6(y)=y^6-15y^4+45y^2-15$。对任何固定 $k$，由第94.2节带权估计，逐项求 $k$ 阶导数之后同样具有全实轴一致的 $O_{\alpha,k}(\varepsilon^3)$ 余项。这说明该展开针对固定的 $\alpha$ 及固定求导阶数；并不保证 $\alpha$ 接近零或一时常数稳定。

## 94.4 鞍点密度的下一阶修正

令 $x\downarrow0$，取鞍点 $t=t_x=(\alpha/x)^{1/(1-\alpha)}$，使 $m_t=x$，并令 $I(x)=(1-\alpha)t_x^\alpha$。由第92章换测度，$f_\alpha(x)=e^{-I(x)}p_{t_x}(0)/\sigma_{t_x}$。在 $y=0$，$H_3(0)=0,H_4(0)=3,H_6(0)=-15$，故

$$
p_t(0)=\varphi(0)\big[1+C_\alpha t^{-\alpha}+O_\alpha(t^{-3\alpha/2})\big],
\qquad C_\alpha=3c-\frac{15}2b^2.
$$

化简系数得到

$$
C_\alpha=\frac{(2-\alpha)(2\alpha-1)}{24\alpha(1-\alpha)}.
$$

因此

$$
\boxed{
f_\alpha(x)=\frac{t_x^{(2-\alpha)/2}e^{-(1-\alpha)t_x^\alpha}}{\sqrt{2\pi A}}
\left[1+C_\alpha t_x^{-\alpha}+O_\alpha(t_x^{-3\alpha/2})\right].
}
$$

当 $\alpha=1/2$，该修正项为零，与第90章半稳定的精确密度一致。三阶奇多项式项在均值处为零，但其平方形成六阶偶多项式项参与密度修正；如果只保留复指数的四阶项，就会得到错误的系数。

## 习题

<div data-mb-exercise="ch94-ex01">

由二项式 Taylor 展开详细推导 $\log\chi_t(u)$ 的三、四阶系数，注意 $i$ 的幂次及中心化抵消。

</div>
<div data-mb-exercise="ch94-ex02">

证明第94.2节近频率上的指数余项，在 $|u|\le\varepsilon^{-1/10}$ 时确被 $C\varepsilon^3(1+|u|^{15})$ 乘 Gaussian 控制。

</div>
<div data-mb-exercise="ch94-ex03">

证明对任意固定 $M>0$ 和任意非负整数 $k$，第94.2节远端伸缩指数积分为 $o(\varepsilon^M)$，即超越任意固定幂次的衰减。

</div>
<div data-mb-exercise="ch94-ex04">

求 $\alpha=1/3$ 和 $\alpha=2/3$ 对应的密度修正系数 $C_\alpha$，并解释其符号不同表示什么。

</div>
<div data-mb-exercise="ch94-ex05">

从 Fourier 展开求证 $p_t'(0)=-3b\varphi(0)\varepsilon+O(\varepsilon^3)$，并说明这与在零点处密度值没有 $\varepsilon$ 阶修正相容。

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
