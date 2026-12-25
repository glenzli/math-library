# 第一百零五章　从部分和到极点：算术平均怎样决定 Dirichlet 级数的延拓

前面求得约数和中的 $x\log x$ 与线性项。这两个实变量的主项，其实分别决定相应 Dirichlet 级数的二阶极部和一阶极部。联系来自一个有限恒等式：将每个 $n^{-s}$ 写成它从 $n$ 到统一终点的积分，再交换有限求和。当积分中剩下的部分和增长足够慢，它定义的复函数甚至可以越过原级数的收敛边界。

## 105.1 利用部分和控制复变量的尾部

给定复数列 $(a_n)_{n\ge1}$，对实数 $x\ge1$ 记 $A(x)=\sum_{n\le x}a_n$。对复数 $s$，定义 $n^{-s}=\exp(-s\log n)$，其中对数取实自然对数。对所有实数 $X\ge1$，
$$
 \sum_{n\le X} a_n n^{-s}
 = A(X)X^{-s}+s\int_1^X A(x)x^{-s-1}\,\mathrm dx.
 \tag{105.1}
$$
事实上，对每个 $n\le X$ 有 $n^{-s}=X^{-s}+s\int_n^X x^{-s-1}\,\mathrm dx$，来自沿实轴求导 $x^{-s}$ 的公式。乘 $a_n$ 后作有限求和即可交换积分与和，求和区间为 $n\le x$，从而得到 (105.1)。$s=0$ 时也成立，两端都等于 $A(X)$。

**命题 105.1（部分和与解析表示）。** 若存在实数 $\alpha\ge0$ 及常数 $C$ 使 $|A(x)|\le Cx^\alpha$ 对所有 $x\ge1$ 成立，则 Dirichlet 级数 $F(s)=\sum_{n\ge1}a_n n^{-s}$ 在半平面 $\operatorname{Re}s>\alpha$ 收敛，并且
$$
 F(s)=s\int_1^\infty A(x)x^{-s-1}\,\mathrm dx
 \tag{105.2}
$$
在这个半平面全纯。

**证明。** 记 $\sigma=\operatorname{Re}s$，则 $|A(X)X^{-s}|\le CX^{\alpha-\sigma}$ 趋于零，积分的绝对尾至多 $C\int_X^\infty x^{\alpha-\sigma-1}\,\mathrm dx=CX^{\alpha-\sigma}/(\sigma-\alpha)$。这些界在任一紧子集上一致趋零。因此 (105.1) 的极限就是 (105.2)。

还要确认积分表示的复可微性。在半平面内固定 $s_0$，取 $\varepsilon>0$ 使 $\operatorname{Re}s_0>\alpha+2\varepsilon$。对于 $0<|h|\le\varepsilon$，
$$
 \left|\frac{x^{-h}-1}{h}\right|
 =\left|-(\log x)\int_0^1 x^{-th}\,\mathrm dt\right|
 \le (\log x)x^{\varepsilon}.
$$
所以积分差商的被积函数被 $C(\log x)x^{-1-\varepsilon}$ 控制，该函数在 $[1,\infty)$ 可积。有限区间内差商逐点趋于 $-A(x)(\log x)x^{-s_0-1}$，利用一致可积的尾界可交换微分与积分。因 $s_0$ 可任取，(105.2) 的右端作为 $s$ 与全纯积分的乘积全纯。证毕。

这里用的是部分和的增长，而不是各个 $a_n$ 的绝对和。因此即使原级数在该半平面没有绝对收敛，仍可能获得正规的解析表示。

## 105.2 主项剥离以后，剩下误差决定边界

**定理 105.2。** 若 $A(x)=cx+R(x)$，其中 $c\in\mathbb C$，且 $|R(x)|\le Cx^\theta$ 对 $x\ge1$ 成立，$0\le\theta<1$，则 $F(s)$ 从 $\operatorname{Re}s>1$ 延拓为 $\operatorname{Re}s>\theta$ 上的亚纯函数
$$
 F(s)=\frac{cs}{s-1}+s\int_1^\infty R(x)x^{-s-1}\,\mathrm dx.
 \tag{105.3}
$$
若 $c\ne0$，$s=1$ 是留数为 $c$ 的一阶极点；若 $c=0$，整个半平面内全纯。

**证明。** 部分和满足 $A(x)=O(x)$，故命题 105.1 先在 $\operatorname{Re}s>1$ 给出 (105.2)。此处 $\int_1^\infty x^{-s}\,\mathrm dx=1/(s-1)$，代入 $A(x)=cx+R(x)$ 即得 (105.3)。对误差积分，使用命题 105.1 的差商证明（没有要求 $R$ 本身必须是部分和）可知它在 $\operatorname{Re}s>\theta$ 全纯。显式分式 $cs/(s-1)=c+c/(s-1)$ 的唯一可能极点与留数便给出所述结论。证毕。

例如 $a_n=1$ 时 $A(x)=\lfloor x\rfloor=x-\{x\}$，其中 $0\le\{x\}<1$。因此 Riemann $\zeta$ 函数在绝对收敛半平面之外的一部分由
$$
 \zeta(s)=\frac{s}{s-1}-s\int_1^\infty\{x\}x^{-s-1}\,\mathrm dx
 \qquad(\operatorname{Re}s>0,\ s\ne1)
 \tag{105.4}
$$
表示，且它在一的留数为一。这条表达不要求原级数在 $0<\operatorname{Re}s<1$ 收敛；它所给出的是与原函数一致的亚纯延拓。

## 105.3 线性对数主项与二阶极部

取 $a_n=\tau(n)$。对 $\operatorname{Re}s>1$，绝对收敛的两重和按乘积指标分组给 $\sum_n \tau(n)n^{-s}=\zeta(s)^2$。另一方面，[第五章](05_dirichlet_hyperbola_method.md)证明
$$
 A(x)=x\log x+(2\gamma-1)x+R(x),\qquad R(x)=O(\sqrt x),
$$
这里 $\gamma$ 为调和和减对数的极限。对 $\operatorname{Re}s>1$，分部积分给 $\int_1^\infty(\log x)x^{-s}\,\mathrm dx=1/(s-1)^2$，无穷远边界由 $\operatorname{Re}s>1$ 消失。因此 (105.2) 可写为
$$
 \zeta(s)^2=\frac{s}{(s-1)^2}
 +(2\gamma-1)\frac{s}{s-1}
 +s\int_1^\infty R(x)x^{-s-1}\,\mathrm dx .
$$
最后一项在 $\operatorname{Re}s>1/2$ 全纯。展开前两项，在 $s=1$ 得到主部
$$
 \frac1{(s-1)^2}+\frac{2\gamma}{s-1}.
 \tag{105.5}
$$
既是主项中的 $\log x$ 使极点阶数增一，也要把积分前的 $s$ 展开，才能正确得到一阶系数 $2\gamma$ 而非 $2\gamma-1$。

## 习题

<div data-mb-exercise="ch105-ex01">

令 $a_n=(-1)^{n-1}$，证明 $\eta(s)=\sum_n a_n n^{-s}$ 在 $\operatorname{Re}s>0$ 全纯。在 $\operatorname{Re}s>1$ 证明 $\eta(s)=(1-2^{1-s})\zeta(s)$，并由 $\zeta$ 的留数求 $\eta(1)$。

</div>

<div data-mb-exercise="ch105-ex02">

逐个整数区间计算 $\int_1^\infty\{x\}x^{-2}\,\mathrm dx$，证明其值为 $1-\gamma$。结合 (105.4) 求 $\zeta(s)-1/(s-1)$ 在 $s=1$ 的延拓值。

</div>

<div data-mb-exercise="ch105-ex03">

取 $a_n=\mu(n)^2$，由第六章无平方因子计数给出对应 Dirichlet 级数的亚纯延拓半平面与在一处的留数。再用平方因子反演证明 $\operatorname{Re}s>1$ 时它等于 $\zeta(s)/\zeta(2s)$。

</div>

<div data-mb-exercise="ch105-ex04">

在命题 105.1 的条件下，对 $\operatorname{Re}s=\sigma>\alpha$ 给出 $F(s)-\sum_{n\le X}a_n n^{-s}$ 的显式绝对值上界。说明为什么此界对半平面内的任意紧子集一致趋零。

</div>

<div data-mb-exercise="ch105-ex05">

将 (105.3) 的主项 $cx$ 改成 $cx^\beta$，假设 $\beta>\theta\ge0$。求新的分式与极点留数，并用完全平方数的指示函数作为例子核对。

</div>
