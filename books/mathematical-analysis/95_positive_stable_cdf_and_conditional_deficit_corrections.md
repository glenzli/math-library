# 第九十五章 正稳定小偏差分布函数与条件短缺量的下一阶修正

第93章获得正稳定变量小值事件的精确乘法首项及条件短缺量的单位指数极限。上一章的统一 Edgeworth 型展开进一步允许把倾斜密度在均值附近以明确速度展开。本章对端点层进行积分，给出分布函数下一阶修正、条件密度的归一化修正以及条件矩的下一阶常数。

## 95.1 端点层的统一加性展开

沿用 $t=t_x$、$A=\alpha(1-\alpha)$、$\varepsilon=t^{-\alpha/2}$、$b,c,C_\alpha$ 的记号。第93章的精确分布函数表达式为

$$
F(x)=\frac{e^{-I(x)}}{t\sigma_t}
\int_0^\infty e^{-v}p_t\left(-\frac v{t\sigma_t}\right)dv,
\qquad t\sigma_t=\sqrt A/\varepsilon .
$$

将 $y=-v\varepsilon/\sqrt A$ 代入第94.3节展开。因为 Gaussian 密度及 Hermite 多项式乘 Gaussian 的任意阶导数全局有界，可以利用实变量 Taylor 余项，在所有 $v\ge0$ 得到

$$
\frac{p_t(-v\varepsilon/\sqrt A)}{\varphi(0)}
=1+\varepsilon^2\left(C_\alpha+\frac{3b}{\sqrt A}v-\frac{v^2}{2A}\right)
+O_\alpha(\varepsilon^3(1+v^3)).
$$

逐项看，$\varphi(y)/\varphi(0)=1-y^2/2+O(|y|^3)$；$H_3(y)\varphi(y)/\varphi(0)=-3y+O(y^2)$；偶阶修正项在零取值 $C_\alpha$，离零的误差为 $O(|y|)$。由于全局导数有界，这些 Taylor 余项对于大 $v$ 也是合法的加性上界，再乘 $e^{-v}$ 后可积。这里不声称对很大的 $v$ 是相对误差估计。

## 95.2 CDF 的下一阶系数

令

$$
q_\alpha=\frac{3b}{\sqrt A}=\frac{2-\alpha}{2A},\qquad
P_\alpha(v)=C_\alpha+q_\alpha v-\frac{v^2}{2A}.
$$

因为 $\int_0^\infty v^j e^{-v}dv=j!$，将第95.1节展开积分得到

$$
\int_0^\infty e^{-v}p_t(-v\varepsilon/\sqrt A)dv
=\varphi(0)\left[1+D_\alpha\varepsilon^2+O_\alpha(\varepsilon^3)\right],
$$

其中

$$
D_\alpha=C_\alpha+q_\alpha-\frac1A
=C_\alpha-\frac{1}{2(1-\alpha)}.
$$

代回分布函数表达式，

$$
\boxed{
F(x)=\frac{e^{-(1-\alpha)t^\alpha}}{\sqrt{2\pi A}\,t^{\alpha/2}}
\left[1+D_\alpha t^{-\alpha}+O_\alpha(t^{-3\alpha/2})\right].
}
$$

由上一章密度修正系数和此式还可求反向危险率（密度除以分布函数）的相对修正：

$$
\frac{f_\alpha(x)}{F(x)}
=t_x\left[1+\frac{t_x^{-\alpha}}{2(1-\alpha)}+O_\alpha(t_x^{-3\alpha/2})\right].
$$

注意分布函数的修正并不能单从密度在鞍点处的修正复制出来，因为整个端点附近的局部变化也计入积分。

半稳定例 $\alpha=1/2$ 有 $C_\alpha=0,D_\alpha=-1$，且 $t=1/(4x^2)$，故 $t^{-\alpha}=2x$。于是所得 CDF 首项再乘 $1-2x+O(x^{3/2})$。它与 Gaussian 尾积分的第二项一致：令 $s=1/(2\sqrt x)$，分部积分两次给 $\int_s^\infty e^{-z^2}dz=e^{-s^2}(2s)^{-1}[1-(2s^2)^{-1}+O(s^{-4})]$，其相对修正确为 $-2x$；此特殊情形直接积分甚至可得到更小的余项。

## 95.3 单位指数极限的条件密度修正

第93章的条件短缺量 $V_x=t_x(x-X)$ 在条件 $X\le x$ 下具有密度

$$
h_x(v)=\frac{e^{-v}p_t(-v/(t\sigma_t))}{\int_0^\infty e^{-z}p_t(-z/(t\sigma_t))dz},\qquad v\ge0.
$$

利用上两节结果并展开严格正分母的倒数，

$$
h_x(v)=e^{-v}\left[1+\varepsilon^2 Q_\alpha(v)
+O_\alpha(\varepsilon^3(1+v^3))\right],
$$

其中

$$
Q_\alpha(v)=P_\alpha(v)-D_\alpha
=q_\alpha(v-1)-\frac{v^2-2}{2A}.
$$

余项是全半轴一致的加性加权界。指数密度修正项的平均值确为零：$\int_0^\infty e^{-v}Q_\alpha(v)dv=0$，这正对应归一化要求。特别 $\|h_x-e^{-(\cdot)}\|_{L^1}=O_\alpha(\varepsilon^2)=O_\alpha(t_x^{-\alpha})$。这里原始密度的鞍点系数 $C_\alpha$ 因归一化抵消，条件密度的首个修正只保留端点层的线性和二次形状。

## 95.4 条件矩与方差的渐近修正

对固定实数 $r>-1$，$v^r(1+v^3)e^{-v}$ 可积，所以逐项积分。用 Gamma 递推 $\Gamma(r+2)=(r+1)\Gamma(r+1)$，可得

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

特别 $r=1,2$ 得

$$
\begin{aligned}
\mathbb E[V_x\mid X\le x]
&=1-\frac{2+\alpha}{2A}t_x^{-\alpha}+O_\alpha(t_x^{-3\alpha/2}),\\
\operatorname{Var}(V_x\mid X\le x)
&=1-\frac{4+\alpha}{A}t_x^{-\alpha}+O_\alpha(t_x^{-3\alpha/2}).
\end{aligned}
$$

还原 $X$ 的条件均值和方差只须分别使用 $X=x-V_x/t_x$ 以及方差的 $t_x^{-2}$ 尺度。这些系数依赖稳定指数的显式 Taylor 结构；一般 Bernstein 指数需要新的复分析与局部极限估计，不能直接套用本章修正。

## 习题

<div data-mb-exercise="ch95-ex01">

由上一章的 Hermite 展开计算 $p_t(-v\varepsilon/\sqrt A)/\varphi(0)$ 的二阶系数，并证明把其余项乘 $e^{-v}$ 后在整个正半轴可积且总误差为 $O(\varepsilon^3)$。

</div>
<div data-mb-exercise="ch95-ex02">

计算 $\alpha=1/3$ 时的 $C_\alpha,D_\alpha$ 以及反向危险率的相对修正系数。

</div>
<div data-mb-exercise="ch95-ex03">

从 $\alpha=1/2$ 的 Gaussian 尾积分连续两次分部积分，独立得到分布函数相对修正 $-2x$，并给出余项相对阶数。

</div>
<div data-mb-exercise="ch95-ex04">

证明 $Q_\alpha$ 在单位指数密度下均值为零，并计算其 $v$、$v^2$ 两个加权积分。由此重建条件均值与方差修正。

</div>
<div data-mb-exercise="ch95-ex05">

计算给定 $X\le x$ 条件下短缺量 $x-X$ 的负半阶矩的下一阶修正，并解释为何本章方法不适用于 $r=-1$ 的负阶矩。

</div>

[本章习题解答](SOLUTIONS.md#第九十五章)
