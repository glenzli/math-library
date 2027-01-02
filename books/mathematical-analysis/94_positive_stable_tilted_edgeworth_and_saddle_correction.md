# 第九十四章　正稳定倾斜密度的 Edgeworth 型展开与鞍点修正

第92章证明了倾斜正稳定变量标准化密度的一致高斯局部极限。本章通过显式复幂的三、四阶 Taylor 展开控制非高斯修正项，建立带权 Fourier 积分余项估计及 Hermite 多项式密度展开，从而求得原密度鞍点渐近式的下一阶修正。

## 94.1　小参数与复指数的 Taylor 展开

固定 $\alpha\in(0,1)$，设 $\mathbb Ee^{-tX}=e^{-t^\alpha}$。沿用第92章的指数倾斜及密度记号、均值 $m_t=\alpha t^{\alpha-1}$、方差 $\sigma_t^2=A t^{\alpha-2}$，其中 $A=\alpha(1-\alpha)$。令

$$
\varepsilon=t^{-\alpha/2},\qquad
b=\frac{2-\alpha}{6\sqrt A},\qquad
c=\frac{(2-\alpha)(3-\alpha)}{24A}.
$$

倾斜后标准化变量的特征函数 $\chi_t(u)$ 可表示为

$$
\chi_t(u)=\exp\{t^\alpha-(t-iu/\sigma_t)^\alpha-iu m_t/\sigma_t\}.
$$

将 $v=u/(t\sigma_t)=u\varepsilon/\sqrt A$ 代入，主值幂 $(1-iv)^\alpha$ 在 $|v|\le1/2$ 上 Taylor 展开到四次项，五阶余项可统一界为 $C_\alpha |v|^5$。指数中的线性项由中心化抵消，得到（这里 $\log$ 指上述在频率零点取零的连续对数）

$$
\log\chi_t(u)=-u^2/2-i b u^3\varepsilon+c u^4\varepsilon^2
+O_\alpha(|u|^5\varepsilon^3).
$$

二次项对应于单位方差，三次项纯虚，四次项实系数为正。该局部展开只适用于频率 $|u|\varepsilon$ 小的范围；为获得密度反演后的一致余项，还须控制远频区域。

## 94.2　带权积分误差与频率尾部

定义 Fourier 近似函数（不要求它本身是概率测度的特征函数）

$$
\chi_t^{\rm app}(u)=e^{-u^2/2}
\left[1-i b u^3\varepsilon+
\left(cu^4-\tfrac12 b^2u^6\right)\varepsilon^2\right].
$$

选择频率阈值 $R_\varepsilon=\varepsilon^{-1/10}$。当 $\varepsilon>0$ 充分小，在 $|u|\le R_\varepsilon$ 上有 $|v|\le \varepsilon^{9/10}/\sqrt A\le1/2$，故可应用上节 Taylor 展开，且 $\varepsilon |u|^3\le\varepsilon^{7/10}$、$\varepsilon^2|u|^4\le\varepsilon^{8/5}$、$\varepsilon^3|u|^5\le\varepsilon^{5/2}$，所以指数中除二次项外的部分一致趋于零。写其为 $a_1+a_2+R$，其中 $a_1=-ibu^3\varepsilon$、$a_2=cu^4\varepsilon^2$、$|R|\le C|u|^5\varepsilon^3$。利用复指数二阶 Taylor 展开的余项估计

$$
|e^z-1-z-z^2/2|\le C|z|^3\quad(|z|\le1),
$$

与 $1+a_1+a_2+a_1^2/2$ 比较，得到

$$
|\chi_t(u)-\chi_t^{\rm app}(u)|
\le C_\alpha\varepsilon^3(1+|u|^{15})e^{-u^2/2}
$$

在此区间一致成立。明确地，令 $z=a_1+a_2+R$，有 $|e^z-1-a_1-a_2-a_1^2/2|\le|R|+|z^2-a_1^2|/2+C|z|^3$。二次差用 $2|a_1||a_2+R|+|a_2+R|^2$ 控制，各项至少含 $\varepsilon^3$、$|u|$ 的幂不超过10；三次项用 $(x+y+w)^3\le9(x^3+y^3+w^3)$（非负 $x,y,w$）控制，幂次至多15。取 $\varepsilon\le1$，即得统一界。

当 $|u|>R_\varepsilon$，第92.2节给

$$
|\chi_t(u)|\le e^{-c_\alpha\min(u^2,|u|^\alpha)}.
$$

对任意固定整数 $k\ge0$、实数 $M>0$，乘 $|u|^k$ 后的远端积分为 $o_{\alpha,k,M}(\varepsilon^M)$，因为对 $|u|>R_\varepsilon$，可将伸展指数型衰减因子分出 $e^{-c_\alpha R_\varepsilon^\alpha/2}$，另一部分乘任意固定幂后仍可积。近似函数的高斯尾同理（$\varepsilon\le1$ 时其多项式系数一致有界）。综上

$$
\int_\mathbb R (1+|u|^k)|\chi_t(u)-\chi_t^{\rm app}(u)|\,du
=O_{\alpha,k}(\varepsilon^3).
$$

该带权积分估计不仅是逐点频率展开，还足以控制密度及各固定阶导数的 Fourier 反演误差。

## 94.3　密度的 Hermite 多项式展开

记 $\varphi(y)=(2\pi)^{-1/2}e^{-y^2/2}$ 和概率型 Hermite 多项式 $H_j(y)=(-1)^j\varphi^{(j)}(y)/\varphi(y)$。由 Fourier 逆变换，乘因子 $(-iu)^j$ 对应第 $j$ 阶密度导数。具体地，$-iu^3=-(-iu)^3$、$u^4=(-iu)^4$、$-u^6=(-iu)^6$，再利用 $\varphi^{(j)}=(-1)^jH_j\varphi$，由此得到密度的展开式

$$
\begin{aligned}
p_t(y)
={}&\varphi(y)
+\varepsilon bH_3(y)\varphi(y)\\
&+\varepsilon^2\left[c H_4(y)+\frac{b^2}2 H_6(y)\right]\varphi(y)
+O_\alpha(\varepsilon^3).
\end{aligned}
$$

余项在整个实轴上的上确界不超过所示阶数的上界。特别 $H_3(y)=y^3-3y$、$H_4(y)=y^4-6y^2+3$、$H_6(y)=y^6-15y^4+45y^2-15$。对任何固定 $k$，由第94.2节带权估计，逐项求 $k$ 阶导数后，仍具有全实轴一致的 $O_{\alpha,k}(\varepsilon^3)$ 余项。这说明该展开针对固定的 $\alpha$ 及固定求导阶数；不要求且不保证余项常数在 $\alpha$ 接近零或一时一致有界。

## 94.4　鞍点密度的下一阶修正

当 $x\downarrow0$ 时，取鞍点 $t=t_x=(\alpha/x)^{1/(1-\alpha)}$，使 $m_t=x$，并令 $I(x)=(1-\alpha)t_x^\alpha$。由第92章测度变换关系，$f_\alpha(x)=e^{-I(x)}p_{t_x}(0)/\sigma_{t_x}$。在 $y=0$，$H_3(0)=0,H_4(0)=3,H_6(0)=-15$，故

$$
p_t(0)=\varphi(0)\big[1+C_\alpha t^{-\alpha}+O_\alpha(t^{-3\alpha/2})\big],
\qquad C_\alpha=3c-\frac{15}2b^2.
$$

整理系数，得到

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

当 $\alpha=1/2$，该阶修正系数为零（这里的余项界仍成立，不据此断言一般更高阶系数），与第90章指数 $1/2$ 的精确密度一致。三阶奇多项式项在均值处为零，但特征指数三阶项经指数展开产生的平方项形成六阶偶多项式修正；如果只保留复指数的四阶项，则不能得到正确的二阶修正系数。

## 94.5　习题

<div data-mb-exercise="ch94-ex01">

**习题 94.1（三、四阶复指数系数）。** 由二项式 Taylor 展开详细推导 $\log\chi_t(u)$ 的三、四阶系数，注意 $i$ 的幂次及中心化抵消。

</div>
<div data-mb-exercise="ch94-ex02">

**习题 94.2（近频率 Taylor 余项）。** 证明第94.2节近频率上的指数余项，在 $|u|\le\varepsilon^{-1/10}$ 时确被 $C\varepsilon^3(1+|u|^{15})$ 乘 Gaussian 控制。

</div>
<div data-mb-exercise="ch94-ex03">

**习题 94.3（频率尾积分的超幂衰减）。** 证明对任意固定 $M>0$ 和任意非负整数 $k$，第94.2节远端伸缩指数积分为 $o(\varepsilon^M)$，即超越任意固定幂次的衰减。

</div>
<div data-mb-exercise="ch94-ex04">

**习题 94.4（两个指数的密度修正系数）。** 求 $\alpha=1/3$ 和 $\alpha=2/3$ 对应的密度修正系数 $C_\alpha$，并解释其符号不同表示什么。

</div>
<div data-mb-exercise="ch94-ex05">

**习题 94.5（倾斜密度在中心的导数）。** 从 Fourier 展开求证 $p_t'(0)=-3b\varphi(0)\varepsilon+O(\varepsilon^3)$，并说明这与在零点处密度值没有 $\varepsilon$ 阶修正相容。

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
