# 第一百四十八章 有限阶亚纯函数的平移特征与差分对数导数引理

第134、146章通过对数导数估计处理微分方程。差分方程则把 $f(z)$ 与固定平移的 $f(z+c)$ 联系起来，必须了解两者的商。本章利用同一 Poisson–Jensen 表达推导有限阶差分引理，并另外通过球面面积特征获得单步平移的增长比较。两者分别服务于邻近函数和完整特征函数，不能混用。

## 148.1 平移的球面特征比较

设 $f$ 为平面非恒等无穷的亚纯函数，使用第133章规范
$$
A_f(r)=\frac1\pi\int_{|z|<r}(f^\#)^2dA(z),\quad
T_A(r,f)=\int_0^r A_f(t)\frac{dt}{t},
\quad T_A(r,f)=T(r,f)+O(1).
$$
给定固定 $c\in\mathbb C$，令 $f_c(z)=f(z+c)$、$q=|c|$。盘包含 $\{|z-c|<t\}\subset\{|z|<t+q\}$ 给 $A_{f_c}(t)\le A_f(t+q)$。对每个固定 $\eta>0$，取 $t_0>0$ 足够大使 $q/t_0\le\eta$。若 $r>t_0$，由面积积分
$$
\begin{aligned}
T_A(r,f_c)
&\le T_A(t_0,f_c)+\int_{t_0}^r A_f(t+q)\frac{dt}{t}\\
&=T_A(t_0,f_c)+\int_{t_0+q}^{r+q}\frac{A_f(s)}{s-q}ds\\
&\le T_A(t_0,f_c)+(1+\eta)T_A(r+q,f).
\end{aligned}
$$
最后一步是 $s/(s-q)=1+q/(s-q)\le1+\eta$，且 $A_f$ 非负。由于零端球面面积局部有界，$T_A(t_0,f_c)$ 有限；用第133章与通常特征的有界差，便得到
$$
\boxed{T(r,f_c)\le (1+\eta)T(r+|c|,f)+O_{f,c,\eta}(1).}
$$
相对于平移函数再平移 $-c$，也有反向比较。特别有限阶 $\rho=\limsup_{r\to\infty}\log^+T(r,f)/\log r$ 在平移下保持不变。这不是声称 $T(r,f_c)-T(r,f)=O(1)$；平移在剧烈增长区间仍可能显著改变特征，本结论精确记录了半径平移。

## 148.2 圆周对数距离差的一致控制

下面设 $f\not\equiv0,\infty$，考虑比值 $f_c/f$。固定 $0<\alpha<1$，第134章证明
$$
\frac1{2\pi}\int_0^{2\pi}|re^{i\theta}-a|^{-\alpha}d\theta\le C_\alpha r^{-\alpha}
$$
对所有 $a\in\mathbb C$ 成立，包括 $a$ 位于圆周的情形。简单不等式 $\log(1+t)\le C_\alpha t^\alpha$ 对 $t\ge0$ 成立：在 $0\le t\le1$ 可由 $\log(1+t)\le t\le t^\alpha$，在 $t\ge1$ 由 $\int_1^t u^{\alpha-1}du$ 上界 $\log t$ 并加常数。

对 $z$ 不等于 $a,a-c$，三角不等式在两个方向给
$$
\begin{aligned}
\left|\log\frac{|z+c-a|}{|z-a|}\right|
&\le \log\left(1+\frac{q}{|z-a|}\right)
+\log\left(1+\frac{q}{|z+c-a|}\right)\\
&\le C_\alpha q^\alpha\left(|z-a|^{-\alpha}+|z-(a-c)|^{-\alpha}\right).
\end{aligned}
$$
对 $|z|=r$ 取圆周平均，得到
$$
\frac1{2\pi}\int_0^{2\pi}
\left|\log|re^{i\theta}+c-a|-\log|re^{i\theta}-a|\right|d\theta
\le C'_\alpha(q/r)^\alpha .
$$
所有奇点可从积分中剔除一个零测集，而右侧统一可积。与直接积分 $|z-a|^{-1}$ 不同，该估计不会因零点正落在圆周上失效。

## 148.3 由 Poisson–Jensen 得差分邻近估计

令 $r$ 充分大（$r>2q+2$），选 $2r<R<3r$，使 $|z|=R$ 不含 $f$ 的零极点；这总能做到，因为离散零极点只排除可数半径。对 $z$ 和 $z+c$ 在该圆盘内使用第134章的 Poisson–Jensen 公式。其边界积分核为
$$
\operatorname{Re}\frac{Re^{i\varphi}+z}{Re^{i\varphi}-z}.
$$
对 $z$ 沿连接 $z,z+c$ 的线段，复解析核导数绝对值 $\le2R/(R-r-q)^2\le C/r$，所以边界积分的两点差绝对值不超过
$$
\frac{Cq}{r}\frac1{2\pi}\int_0^{2\pi}|\log|f(Re^{i\varphi})||\,d\varphi
=\frac{Cq}{r}(m(R,f)+m(R,1/f)).
$$
由第一基本定理，括号 $\le2T(R,f)+O(1)$。

圆盘的 Blaschke 项写为
$$
\log|B_{a,R}(z)|=\log R+\log|z-a|-\log|R^2-\overline a z|.
$$
若 $|a|<R$，最后一项的解析对数导数大小沿连接线段统一不超过 $1/(R-r-q)\le C/r$，所以其差绝对值至多 $Cq/r$。第一项抵消，中间项的圆周绝对平均由第2节控制 $\le C_\alpha(q/r)^\alpha$。零和极点的总个数（计重数）不超过 $C(T(4r,f)+1)$：因为对 $|a|\le3r$ 的零点，在 $N(4r,1/f)$ 中至少贡献固定正数 $\log(4/3)$；极点同理。若原点为零极点，它的计数项是重数乘 $\log(4r)$，对充分大 $r$ 同样满足下界，再用第一基本定理。需要时可用第133章 $T=T_A+O(1)$ 的近似单调性控制 $T(R)$。

将全部项相加取圆平均，由 $\log^+|f(z+c)/f(z)|\le|\log|f(z+c)|-\log|f(z)||$，得到
$$
\boxed{m(r,f_c/f)\le C_{f,c,\alpha}r^{-\alpha}(T(4r,f)+1).}
$$
$c=0$ 时左边为零。固定 $c\ne0$ 情形，已把 $q$ 的因子吸收到常数中，且 $r^{-1}\le r^{-\alpha}$。这一估计对所有充分大的 $r$ 成立；选取的中间半径 $R$ 不是最终估计中需要排除的半径。

若 $f$ 为有限阶 $\rho$，则对任何 $\varepsilon>0$，$T(4r,f)+1=O(r^{\rho+\varepsilon/2})$。选 $\alpha$ 充分接近一，例如 $1-\alpha<\varepsilon/2$，可得
$$
\boxed{m(r,f(z+c)/f(z))=O_{f,c,\varepsilon}(r^{\rho-1+\varepsilon}).}
$$
这就是有限阶差分对数导数型估计。在 $\rho<1$ 时，取 $\varepsilon<1-\rho$，邻近函数趋零。对于一般有限阶函数，本章的上界在给定阶数的增长尺度上很小，但没有给出在所有半径上与真实 $T(r,f)$ 的比都趋零：该函数可能有很不规则的增长。后面在使用亏值时会明确如何选择增长子序列，而不是假设不存在这种不规则性。

## 148.4 典型例子的阶数核对

对 $f(z)=\exp(z^n)$、整数 $n\ge2$，固定实 $c>0$，
$$
f(z+c)/f(z)=\exp((z+c)^n-z^n).
$$
指数多项式首项为 $nc z^{n-1}$，其余项在圆周上一致为 $O(r^{n-2})$。因为正部函数 $u\mapsto\max(u,0)$ 为 1-Lipschitz，
$$
m(r,f_c/f)
=\frac1{2\pi}\int_0^{2\pi}\big(nc r^{n-1}\cos((n-1)\theta)+O(r^{n-2})\big)_+d\theta
=\frac{nc}{\pi}r^{n-1}+O(r^{n-2}).
$$
这里非零整数频率下 $\cos$ 正部的圆周平均为 $1/\pi$。同样 $T(r,f)=m(r,f)=r^n/\pi$（无极点），阶为 $n$。所以差分邻近估计的 $r^{\rho-1+\varepsilon}$ 幂次就一般整数阶函数而言不可能统一改成 $o(r^{\rho-1})$。当 $n=1,c>0$，比值恒为 $e^c$，邻近函数为常数 $c$，也符合阶数零幂的结论。并非每个平移方向都产生相同常数，比如 $e^z$ 的纯虚平移比值模为一。

## 习题

<div data-mb-exercise="ch148-ex01">

利用 Ahlfors–Shimizu 面积积分证明固定平移的完整特征比较，推导阶数不变。

</div>
<div data-mb-exercise="ch148-ex02">

证明圆周上两点对数距离差的 $O((|c|/r)^\alpha)$ 一致上界，说明为什么允许奇点落在圆周。

</div>
<div data-mb-exercise="ch148-ex03">

从 Poisson–Jensen 公式逐项证明差分邻近函数的 $r^{-\alpha}(T(4r,f)+1)$ 估计，核对零极点计数。

</div>
<div data-mb-exercise="ch148-ex04">

从上一题得到有限阶差分对数导数引理和阶数小于一时的结论，说明为何不必排除最终估计的半径。

</div>
<div data-mb-exercise="ch148-ex05">

对 $e^{z^n}$ 和实正平移计算差分邻近函数首项及原函数阶数，核对幂次数量级的必要性。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十八章)
