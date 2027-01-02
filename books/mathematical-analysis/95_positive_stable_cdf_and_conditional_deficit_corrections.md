# 第九十五章　正稳定小值概率与条件短缺量的下一阶修正

第93章求得正稳定分布的小值概率首项，并证明条件短缺量收敛至参数为一的指数分布。本章利用上一章的 Edgeworth 型密度展开，在端点尺度上计算分布函数、条件密度及条件矩的下一阶修正。

## 95.1　端点层的一致加性展开

沿用记号 $t=t_x$、$A=\alpha(1-\alpha)$、$\varepsilon=t^{-\alpha/2}$、$b,c,C_\alpha$。固定 $0<\alpha<1$，$x\downarrow0$，第93章的精确分布函数表达式为

$$
F(x)=\frac{e^{-I(x)}}{t\sigma_t}
\int_0^\infty e^{-v}p_t\left(-\frac v{t\sigma_t}\right)dv,
\qquad t\sigma_t=\sqrt A/\varepsilon .
$$

将 $y=-v\varepsilon/\sqrt A$ 代入第94.3节展开。因为 Gaussian 密度及 Hermite 多项式乘 Gaussian 的任意阶导数全局有界，由实变量 Taylor 余项估计，在所有 $v\ge0$ 得到

$$
\frac{p_t(-v\varepsilon/\sqrt A)}{\varphi(0)}
=1+\varepsilon^2\left(C_\alpha+\frac{3b}{\sqrt A}v-\frac{v^2}{2A}\right)
+O_\alpha(\varepsilon^3(1+v^3)).
$$

具体地，$\varphi(y)/\varphi(0)=1-y^2/2+O(|y|^3)$；$H_3(y)\varphi(y)/\varphi(0)=-3y+O(y^2)$；偶阶修正项在零点取值 $C_\alpha$，与零点取值之差因一阶导数全局有界而为 $O_\alpha(|y|)$。由于全局导数有界，这些 Taylor 余项对所有 $v\ge0$ 均为有效的加性误差上界，乘以 $e^{-v}$ 后可积。该误差界不是对整个半轴的相对误差估计。

## 95.2　分布函数及反向风险率的修正

令

$$
q_\alpha=\frac{3b}{\sqrt A}=\frac{2-\alpha}{2A},\qquad
P_\alpha(v)=C_\alpha+q_\alpha v-\frac{v^2}{2A}.
$$

因为对于整数 $j\ge0$ 有 $\int_0^\infty v^j e^{-v}dv=j!$，将第95.1节展开积分得到

$$
\int_0^\infty e^{-v}p_t(-v\varepsilon/\sqrt A)dv
=\varphi(0)\left[1+D_\alpha\varepsilon^2+O_\alpha(\varepsilon^3)\right],
$$

其中

$$
D_\alpha=C_\alpha+q_\alpha-\frac1A
=C_\alpha-\frac{1}{2(1-\alpha)}.
$$

代入分布函数的精确积分表示，

$$
\boxed{
F(x)=\frac{e^{-(1-\alpha)t^\alpha}}{\sqrt{2\pi A}\,t^{\alpha/2}}
\left[1+D_\alpha t^{-\alpha}+O_\alpha(t^{-3\alpha/2})\right].
}
$$

由于两首项分别严格正，且分母的归一化因子为 $1+D_\alpha\varepsilon^2+O_\alpha(\varepsilon^3)$，其倒数为 $1-D_\alpha\varepsilon^2+O_\alpha(\varepsilon^3)$，结合上一章密度修正式即可求反向风险率（密度与分布函数之比）的相对修正：

$$
\frac{f_\alpha(x)}{F(x)}
=t_x\left[1+\frac{t_x^{-\alpha}}{2(1-\alpha)}+O_\alpha(t_x^{-3\alpha/2})\right].
$$

注意分布函数的修正不能直接由密度在鞍点处的修正给出，因为端点层的密度变化亦对积分修正产生贡献。

指数 $1/2$ 的实例 $\alpha=1/2$ 有 $C_\alpha=0,D_\alpha=-1$，且 $t=1/(4x^2)$，故 $t^{-\alpha}=2x$。于是所得分布函数首项乘以 $1-2x+O(x^{3/2})$。它与 Gaussian 尾积分的第二项一致：令 $s=1/(2\sqrt x)$，分部积分两次给 $\int_s^\infty e^{-z^2}dz=e^{-s^2}(2s)^{-1}[1-(2s^2)^{-1}+O(s^{-4})]$，相对修正项为 $-2x$；该特殊情形的直接积分还给出更高阶的余项控制。

## 95.3　条件指数密度的归一化修正

第93章的条件短缺量 $V_x=t_x(x-X)$ 在条件 $X\le x$ 下具有密度

$$
h_x(v)=\frac{e^{-v}p_t(-v/(t\sigma_t))}{\int_0^\infty e^{-z}p_t(-z/(t\sigma_t))dz},\qquad v\ge0.
$$

由前两节的结果，分母除以 $\varphi(0)$ 后为 $1+D_\alpha\varepsilon^2+O_\alpha(\varepsilon^3)$，充分小的 $x$ 时统一远离零。其倒数为 $1-D_\alpha\varepsilon^2+O_\alpha(\varepsilon^3)$，乘分子的全半轴加性展开；交叉项 $O_\alpha(\varepsilon^4(1+v^2))$ 被 $O_\alpha(\varepsilon^3(1+v^3))$ 控制，

$$
h_x(v)=e^{-v}\left[1+\varepsilon^2 Q_\alpha(v)
+O_\alpha(\varepsilon^3(1+v^3))\right],
$$

其中

$$
Q_\alpha(v)=P_\alpha(v)-D_\alpha
=q_\alpha(v-1)-\frac{v^2-2}{2A}.
$$

余项是整个正半轴上的一致加性加权误差界。指数密度修正项的加权积分为零：$\int_0^\infty e^{-v}Q_\alpha(v)dv=0$，这与密度的归一化条件一致。特别 $\|h_x-e^{-(\cdot)}\|_{L^1}=O_\alpha(\varepsilon^2)=O_\alpha(t_x^{-\alpha})$。这里原密度的鞍点系数 $C_\alpha$ 因归一化抵消，条件密度的首个修正仅保留端点层线性项与二次项的归一化修正。

## 95.4　条件矩与方差的下一阶渐近

对固定实数 $r>-1$，$v^r(1+v^3)e^{-v}$ 可积，故可逐项积分。用 Gamma 递推 $\Gamma(r+2)=(r+1)\Gamma(r+1)$，可得

$$
\begin{aligned}
\int_0^\infty v^r e^{-v}Q_\alpha(v)dv
&=q_\alpha r\Gamma(r+1)
-\frac{(r+1)(r+2)-2}{2A}\Gamma(r+1)\\
&=-\frac{r(r+1+\alpha)}{2A}\Gamma(r+1).
\end{aligned}
$$

因此

$$
\boxed{
\mathbb E[V_x^r\mid X\le x]
=\Gamma(r+1)\left[1-\frac{r(r+1+\alpha)}{2A}t_x^{-\alpha}
+O_{\alpha,r}(t_x^{-3\alpha/2})\right].
}
$$

特别地，取 $r=1,2$ 并用二阶原点矩减去一阶原点矩的平方，得

$$
\begin{aligned}
\mathbb E[V_x\mid X\le x]
&=1-\frac{2+\alpha}{2A}t_x^{-\alpha}+O_\alpha(t_x^{-3\alpha/2}),\\
\operatorname{Var}(V_x\mid X\le x)
&=1-\frac{4+\alpha}{A}t_x^{-\alpha}+O_\alpha(t_x^{-3\alpha/2}).
\end{aligned}
$$

由 $X=x-V_x/t_x$，条件均值为 $x-t_x^{-1}\mathbb E[V_x\mid X\le x]$，条件方差为 $t_x^{-2}\operatorname{Var}(V_x\mid X\le x)$，可直接代入上述展开。这些系数依赖稳定指数的显式 Taylor 结构；一般 Bernstein 指数需要新的复分析与局部极限估计，不能直接使用本章的修正系数。

## 95.5　习题

<div data-mb-exercise="ch95-ex01">

**习题 95.1（端点层的二阶系数与误差）。** 由上一章的 Hermite 展开计算 $p_t(-v\varepsilon/\sqrt A)/\varphi(0)$ 的二阶系数，并证明把其余项乘 $e^{-v}$ 后在整个正半轴可积且总误差为 $O(\varepsilon^3)$。

</div>
<div data-mb-exercise="ch95-ex02">

**习题 95.2（分布函数与反向风险率修正）。** 计算 $\alpha=1/3$ 时的 $C_\alpha,D_\alpha$ 以及反向风险率的相对修正系数。

</div>
<div data-mb-exercise="ch95-ex03">

**习题 95.3（高斯尾积分的第二项）。** 从 $\alpha=1/2$ 的 Gaussian 尾积分连续两次分部积分，独立得到分布函数相对修正 $-2x$，并给出余项相对阶数。

</div>
<div data-mb-exercise="ch95-ex04">

**习题 95.4（条件修正的归一化与矩）。** 证明 $Q_\alpha$ 在单位指数密度下均值为零，并计算其 $v$、$v^2$ 两个加权积分。由此重建条件均值与方差修正。

</div>
<div data-mb-exercise="ch95-ex05">

**习题 95.5（条件负半阶矩与临界发散）。** 计算给定 $X\le x$ 条件下短缺量 $x-X$ 的负半阶矩的下一阶修正，并解释为何本章方法不适用于 $r=-1$ 的负阶矩。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
