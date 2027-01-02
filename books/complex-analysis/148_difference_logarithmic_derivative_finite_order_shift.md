# 第一百四十八章 有限阶亚纯函数的平移特征与差分对数导数引理

第134、146章的对数导数估计可用于微分方程。对于差分方程，需要考察函数 $f(z)$ 与固定平移 $f(z+c)$ 的关系。本章从 Ahlfors–Shimizu 面积特征出发，建立平移特征的比较不等式；再由 Poisson–Jensen 公式证明固定平移下函数商的邻近函数估计。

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
末式由 $s/(s-q)=1+q/(s-q)\le1+\eta$ 及 $A_f$ 的非负性得到。因球面导数在原点附近局部有界，积分 $T_A(t_0,f_c)$ 有限；再利用第133章面积特征与通常特征的有界差，得
$$
\boxed{T(r,f_c)\le (1+\eta)T(r+|c|,f)+O_{f,c,\eta}(1).}
$$
将上述估计施用于平移函数的反向平移 $-c$，可得逆向比较。因此有限阶 $\rho=\limsup_{r\to\infty}\log^+T(r,f)/\log r$ 在平移下保持不变。此估计包含半径的固定增量，不等价于同一半径的特征差为 $T(r,f_c)-T(r,f)=O(1)$。

为验证阶不变性，在任何非恒定有限阶情形，对任意 $\varepsilon>0$，由阶的定义有 $T(s,f)+1=O(s^{\rho+\varepsilon})$，因固定 $q=|c|$ 有 $(r+q)^{\rho+\varepsilon}=O(r^{\rho+\varepsilon})$，故上述比较给 $\rho(f_c)\le\rho(f)$。再对 $f_c$ 应用相反的平移得到逆不等式。若某函数为无穷阶，同一论证说明另一函数也不可能为有限阶。常值函数的特征按 $\log^+0=0$ 的约定其阶为零，平移不改变它。

## 148.2 圆周对数距离差的一致积分估计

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
圆周上的奇点形成零测集，其余点上的统一可积上界保证上述积分有限；特别地，含圆周零点的情形也成立。若直接积分 $|z-a|^{-1}$，则这一性质不再成立。

对 $t\ge1$，可以明确取 $\log(1+t)\le\log2+\log t\le\log2+(t^\alpha-1)/\alpha$；当 $0\le t\le1$ 时取 $\log(1+t)\le t^\alpha$。这给出一个仅依赖于 $\alpha$ 的常数，且当 $q=0$ 时两端点对数差恒为零（除共同零极点外）。

## 148.3 Poisson–Jensen 公式与差分邻近估计

令 $r$ 充分大（$r>2q+2$），选取 $2r<R<3r$，使圆周 $|z|=R$ 不含 $f$ 的零极点；零极点集合离散，故排除的半径至多可数。对圆盘内的 $z$ 与 $z+c$ 应用第134章 Poisson–Jensen 公式，其边界积分核为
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
若 $|a|<R$，最后一项所对应解析对数的导数模沿连接线段的上界为 $1/(R-r-q)\le C/r$，故端点差绝对值至多为 $Cq/r$。第一项相消，中间项的圆周绝对平均由第2节界为 $\le C_\alpha(q/r)^\alpha$。圆盘内零极点总数（计重数）不超过 $C(T(4r,f)+1)$：每个非零的 $|a|\le3r$ 的零点在 $N(4r,1/f)$ 中的贡献至少为常数 $\log(4/3)$，极点同理。原点的零极点计数为重数乘 $\log(4r)$，对充分大的 $r$ 也满足该下界。再利用第一基本定理，并以第133章的 $T=T_A+O(1)$ 控制 $T(R)$。

将全部项相加取圆平均，由 $\log^+|f(z+c)/f(z)|\le|\log|f(z+c)|-\log|f(z)||$，得到
$$
\boxed{m(r,f_c/f)\le C_{f,c,\alpha}r^{-\alpha}(T(4r,f)+1).}
$$
当 $c=0$ 时左端为零。对固定的 $c\ne0$，将 $q$ 所产生的因子吸收于常数中，且 $r^{-1}\le r^{-\alpha}$。上述上界对所有充分大的 $r$ 成立；选取辅助半径 $R$ 时的排除条件并未限制最终半径。

若 $f$ 为有限阶 $\rho$，则对任何 $\varepsilon>0$，$T(4r,f)+1=O(r^{\rho+\varepsilon/2})$。选 $\alpha$ 充分接近一，例如 $1-\alpha<\varepsilon/2$，可得
$$
\boxed{m(r,f(z+c)/f(z))=O_{f,c,\varepsilon}(r^{\rho-1+\varepsilon}).}
$$
此即有限阶函数的差分对数导数型估计。若 $\rho<1$，可选择 $\varepsilon<1-\rho$ 使邻近函数趋零。对于一般有限阶函数，上述上界以其增长阶表示，但不能据此断言所得邻近函数与实际特征 $T(r,f)$ 之比在全部半径上趋零。对增长可能不规则的函数，后续关联亏值的论证将使用特征增长的子序列。

上述反射项的估计使用了对整个线段的解析性：若 $u=z+tc$，$0\le t\le1$，则 $|u|\le r+q<R$，且对 $|a|<R$，
$$
|R^2-\overline a u|\ge R^2-|a||u|\ge R(R-r-q)>0.
$$
故在该线段附近可取解析对数，或直接以 $\left|\frac{d}{dt}\log|R^2-\overline a(z+tc)|\right|\le |a|q/(R^2-|a|(r+q))$ 积分。对 $\log|z-a|$ 的部分仅使用两端点的对数差，而不需要求线段避开 $a$。其圆周奇点只可能在 $z=a$ 或 $z=a-c$，由前节分数阶矩估计控制，所以不需对最终半径附加条件。

![图148-1](figures/148_poisson_jensen_shift_geometry.svg)

图148-1　固定圆周 $|z|=r$ 上的点 $z$ 与平移点 $z+c$ 的连接线段均包含于 $|u|\le r+|c|<R$。图取示例比例 $q/r=5/14$、$R/r=5/2$，并令 $z,c$ 同向，仅用于显示最小距离下界 $R-r-q$（实际平移可以任意方向）。由此得到 Poisson–Jensen 边界核和反射项的统一分母下界。

## 148.4 整数阶指数函数的差分估计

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
对于非零整数频率，$\cos$ 的正部的圆周平均为 $1/\pi$。同理 $T(r,f)=m(r,f)=r^n/\pi$（无极点），增长阶为 $n$。因此差分邻近估计的 $r^{\rho-1+\varepsilon}$ 量级不能对全部整数阶函数统一改进为 $o(r^{\rho-1})$。当 $n=1,c>0$ 时，比值恒为 $e^c$，邻近函数等于常数 $c$，亦符合零次幂的量级；不同平移方向的首项可能不同，例如 $e^z$ 的纯虚平移比值模恒为一。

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
