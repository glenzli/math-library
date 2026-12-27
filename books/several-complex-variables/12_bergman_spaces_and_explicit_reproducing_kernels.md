# 第十二章　用全域的平方积分重现一个点的函数值

全纯函数的一个点不能和周围完全无关。第一章在小多圆盘用 Cauchy 公式读出函数值；现在把整个区域都给进来，问哪一份权重能用全域积分读出同一个值，以及这份权重是不是唯一的。这个问题在单位球和单位多圆盘可以算到底，两个答案的差异会在下一章变成不能被坐标变换抹掉的区别。

## 12.1 函数取值是有界线性泛函

设 $\Omega\subset\mathbb C^n$ 是有界域，$dV$ 为通常的 $2n$ 维 Lebesgue 测度，每个复坐标上的单位圆盘面积为 $\pi$。定义 Bergman 空间
$$
A^2(\Omega)=\{f:\Omega\to\mathbb C\text{ 全纯},\
                    \|f\|_2^2=\int_\Omega |f|^2\,dV<\infty\},
\qquad
\langle f,g\rangle=\int_\Omega f\,\overline{g}\,dV ,
$$
内积对第一项线性。全纯代表元若几乎处处相等，就由连续性处处相等，所以可以无歧义地取值。

**定理 12.1（点值与重现核）。** $A^2(\Omega)$ 是 Hilbert 空间。对任意 $w\in\Omega$，存在唯一 $k_w\in A^2(\Omega)$，使 $f(w)=\langle f,k_w\rangle$ 对全部 $f$ 成立。记 $K_\Omega(z,w)=k_w(z)$，则
$$
f(z)=\int_\Omega K_\Omega(z,w)f(w)\,dV(w),\qquad
K_\Omega(z,w)=\overline{K_\Omega(w,z)}.
\tag{12.1}
$$
核对 $z$ 全纯，对 $w$ 反全纯。若 $(e_j)$ 为一组正交归一基，则
$$
K_\Omega(z,w)=\sum_j e_j(z)\overline{e_j(w)}.
\tag{12.2}
$$

**证明。** 若以 $w$ 为中心、每个方向半径均为 $r$ 的闭多圆盘 $P(w,r)$ 在域内，对较小的同心积圆逐坐标使用均值公式，再对半径积分，得到 $f(w)$ 是整个多圆盘上 $f$ 的体积平均。由 Cauchy–Schwarz，
$$
|f(w)|^2\le (\pi r^2)^{-n}\int_{P(w,r)}|f|^2\,dV .
$$
紧子集上的 $w$ 可以取统一的正半径，因此 $A^2$ 中的 $L^2$-Cauchy 序列在任意紧子集上一致 Cauchy；由 Cauchy 公式，其局部一致极限全纯。它又与 $L^2$ 极限在每个紧子集上几乎处处相等，通过紧穷竭知两者在整个域中几乎处处相等。故 $A^2$ 完备，并且取值泛函由不等式有界。Hilbert 空间 Riesz 表示给 $k_w$，且将两个取值泛函相互作用得 $K_\Omega(z,w)=\langle k_w,k_z\rangle=\overline{K_\Omega(w,z)}$；这也给出 (12.1) 的积分形式。

用归一基展开 $k_w$，其第 $j$ 个系数为 $\langle k_w,e_j\rangle=\overline{e_j(w)}$。再在 $z$ 取值，得到 (12.2)。对任意有限部分和，用 Cauchy–Schwarz 及 $\sum_j|e_j(z)|^2=\|k_z\|_2^2$，得紧子集积上统一有界；这等式本身就是 Parseval 公式。将 $\bar w$ 视为独立变量，有限和全纯，局部 Cauchy 估计使有限和等度连续。配合逐点收敛，用紧集上的有限网点可推出局部一致收敛。因此核在 $z,\bar w$ 中全纯。

另外 $K_\Omega(w,w)=\|k_w\|_2^2>0$（常数一已给非零的取值泛函），且
$$
K_\Omega(w,w)=\sup_{\|f\|_2\le1}|f(w)|^2,
\tag{12.3}
$$
因为 Cauchy–Schwarz 给上界，$k_w/\|k_w\|_2$ 取等。对角核一般不恒等于域的体积倒数。下一节的显式公式表明：在单位球和单位多圆盘中，取值点趋向边界时，对角核值趋于无穷。

## 12.2 球和多圆盘上的两套单项式权重

记 $\mathbb D^n=\{z:|z_j|<1\ \forall j\}$、$\mathbb B^n=\{z:\sum_j|z_j|^2<1\}$。多重指标 $\alpha=(\alpha_1,\ldots,\alpha_n)$ 中每项为非负整数，写 $z^\alpha=\prod_j z_j^{\alpha_j}$、$|\alpha|=\sum_j\alpha_j$、$\alpha!=\prod_j\alpha_j!$。

**定理 12.2（两域的显式重现核）。** 在上述 Lebesgue 体积的归一化下，
$$
K_{\mathbb D^n}(z,w)=\frac1{\pi^n}\prod_{j=1}^n(1-z_j\bar w_j)^{-2},
\qquad
K_{\mathbb B^n}(z,w)=\frac{n!}{\pi^n}(1-\textstyle\sum_j z_j\bar w_j)^{-n-1}.
\tag{12.4}
$$

**证明。** 两域都允许各坐标相位独立旋转。在极坐标中，若两个单项式有某个次数不同，相应的相位积分为零，故它们正交。对 $f\in A^2$，固定一个域内的正半径向量周围的坐标环面，可在稍大的多圆盘内用 $f$ 的 Taylor 级数逐项作相位积分，留下对应的 Taylor 系数。因此 $\langle f,z^\alpha\rangle=a_\alpha\|z^\alpha\|_2^2$，其中 $a_\alpha$ 是原点展开的系数；这条等式由对半径再积分得到，积分可交换，因为 $f\,\overline{z^\alpha}$ 可积。若所有这些内积都为零，则 Taylor 系数皆零，由恒等原理知 $f=0$，故正交组归一化后是基。

在多圆盘中，用 $r_j\,dr_j\,d\theta_j$ 逐坐标积分得到 $\|z^\alpha\|_2^2=\pi^n/\prod_j(\alpha_j+1)$。在球中，令 $s_j=r_j^2$，角度积分后剩下
$$
\|z^\alpha\|_2^2=\pi^n
 \int_{s_j\ge0,\ \sum s_j<1}\prod_j s_j^{\alpha_j}\,ds
=\pi^n\frac{\alpha!}{(n+|\alpha|)!}.
$$
最后一条可按维数归纳：固定 $s_n=t$，把其他变量各缩放为 $(1-t)$ 乘单位单纯形上的变量，留下 $t^{\alpha_n}(1-t)^{n-1+\sum_{j<n}\alpha_j}$ 的一维积分；反复分部积分给 $\int_0^1t^a(1-t)^b\,dt=a!b!/(a+b+1)!$，故得上述阶乘式。

将归一单项式代入 (12.2)。多圆盘的每个坐标分别用 $\sum_{k\ge0}(k+1)u^k=(1-u)^{-2}$。球上把多重指标按 $|\alpha|=k$ 分组，多项式公式把总和变为
$$
\frac1{\pi^n}\sum_{k\ge0}\frac{(n+k)!}{k!}
       \left(\sum_j z_j\bar w_j\right)^k.
$$
括号绝对值小于一，由几何级数求 $n$ 次导数可得球上的 (12.4)。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 分别在 $\mathbb D^2$ 和 $\mathbb B^2$ 上求 $z_1^2z_2$ 的平方范数，写出对应归一单项式。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 在单位圆盘内求 $\|f\|_2\le1$ 时 $|f(1/2)|$ 的最大值，并给出一个取等函数。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 不直接引用重现性质，用多圆盘上 (12.4) 的级数积分重现 $f(z)=z_1^2z_2$。指出为何只剩一项。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 分别计算 $\mathbb D^2,\mathbb B^2$ 的 $K(0,0)$，与域的体积比较。该数值差能否单独排除双全纯等价？

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 对有界域 $\Omega_1\subset\Omega_2$，证明同一点 $w\in\Omega_1$ 的核对角值满足 $K_{\Omega_1}(w,w)\ge K_{\Omega_2}(w,w)$，并用两个同心圆盘给出严格例。

</div>

[本章习题解答](SOLUTIONS.md#第十二章)
