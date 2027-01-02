# 第一百三十八章 有理复合的 Nevanlinna 特征、球面势函数与次数乘法

前几章建立了特征函数的对数平均和球面面积表示，并利用第二基本定理研究遗漏值及分歧。本章研究有理映射与亚纯函数复合时的特征增长。通过构造球面上的全局光滑有界势函数，证明复合后的特征函数等于原特征函数乘以有理映射的次数，再加一个关于半径一致有界的余项。

## 138.1 有理映射的齐次表示

设 $R(w)=P(w)/Q(w)$ 是非恒定有理函数，$P,Q$ 互素复多项式，$d=\max(\deg P,\deg Q)\ge1$。在球面无穷处取局部坐标 $\zeta=1/w$，定义反转多项式
$$
\widetilde P(\zeta)=\zeta^d P(1/\zeta),\qquad
\widetilde Q(\zeta)=\zeta^d Q(1/\zeta).
$$
它们在 $\zeta=0$ 至少一个非零，因为最高次数为 $d$。在有限处 $P,Q$ 无公根；所以在两张坐标图上均可用一对不同时为零的全纯函数表示 $R$。

对任意有限目标 $b$，其有限原像由非零多项式 $P-bQ$ 的根给出，根的重数恰为局部映射重数 $e_a$，因为在这些根处 $Q$ 不为零。若原像位于 $\infty$，该重数是 $\widetilde P-b\widetilde Q$ 在零点的阶；它恰补足 $P-bQ$ 次数与 $d$ 的差。对无穷目标则类似处理 $Q$ 与 $\widetilde Q$，使用值域倒数坐标。因此每个球面目标的原像集合有限，且
$$
\boxed{\sum_{a:R(a)=b}e_a=d,\qquad b\in\widehat{\mathbb C}.}
$$
该计重原像数与目标值的选取无关，包括分歧值及无穷远。

## 138.2 球面上的全局势函数及其 Laplace 公式

定义在有限 $w$ 处的实函数
$$
v_R(w)=\tfrac12\log(|P(w)|^2+|Q(w)|^2)
-\frac d2\log(1+|w|^2).
$$
因互素，第一项对所有有限 $w$ 光滑。将 $w=1/\zeta$ 代入，两个对数的尺度奇项 $-d\log|\zeta|$ 正好抵消，得到
$$
v_R(1/\zeta)=\tfrac12\log(|\widetilde P(\zeta)|^2+|\widetilde Q(\zeta)|^2)
-\frac d2\log(1+|\zeta|^2).
$$
由于两个反转多项式在零处不同时消失，上述表达式光滑延拓至 $\zeta=0$。因此 $v_R$ 是球面上的全局光滑实函数，且有界。将 $P,Q$ 同时乘以一个非零常数，仅使 $v_R$ 增加一个常数，不影响相应微分公式。

在 $Q(w)\ne0$ 的邻域，
$$
\tfrac12\log(|P|^2+|Q|^2)
=\tfrac12\log(1+|R|^2)+\log|Q|.
$$
后一项调和，由第133章的计算，前项的平面 Laplace 为 $2(R^\#)^2$，其中球面导数 $R^\#=|R'|/(1+|R|^2)$ 采用该章的规范。若 $Q=0$，则 $P\ne0$，可将第一项写为 $\log|P|+\tfrac12\log(1+|1/R|^2)$。由球面导数在倒数变换下的不变性，得到同一光滑延拓。因此在有限坐标 $w$ 上有
$$
\boxed{\Delta v_R(w)=2(R^\#(w))^2-\frac{2d}{(1+|w|^2)^2}.}
$$
以 $\iota(\zeta)=1/\zeta$ 表示球面倒数变换。在无穷处的倒数坐标中，由普通 Laplace 的全纯坐标换元及倒数对球面线元的等距性，相应公式为
$$
\Delta_\zeta(v_R\circ\iota)(\zeta)=2((R\circ\iota)^\#(\zeta))^2-\frac{2d}{(1+|\zeta|^2)^2}.
$$
等式先对 $\zeta\ne0$ 成立，由两端的光滑或连续延拓可推广至 $\zeta=0$。

## 138.3 复合面积特征的差式及 Nevanlinna 特征乘法

设 $f$ 为复平面非恒定亚纯函数，$g=R\circ f$。在 $f$ 取有限值的邻域，用复合的 Laplace 链式法则 $\Delta(v_R\circ f)=(\Delta v_R)(f)|f'|^2$（因为 $f$ 局部全纯），结合球面导数得
$$
\Delta(v_R\circ f)(z)=2(g^\#(z))^2-2d(f^\#(z))^2.
$$
在 $f$ 的极点邻域，利用坐标 $1/f$ 和上述反转表达式，等式两边均连续且在邻域非极点处相等，故该式在全平面成立。特别地，$v_R\circ f$ 是全平面光滑有界的实函数，没有对数极点奇性；两种球面面积密度之差可以取正值或负值。

应用第133章已经证明的 Green 圆盘均值公式：
$$
\frac1{2\pi}\int_0^{2\pi}v_R(f(re^{i\theta}))d\theta-v_R(f(0))
=\frac1{2\pi}\int_0^r\frac1t\int_{|z|<t}\Delta(v_R\circ f)(z)dA(z)dt.
$$
由于 $v_R$ 在整个球面（包括无穷远）连续，即使积分圆周经过 $f$ 的极点，左端亦无奇性。将微分恒等式代入右端，则恰得 $T_A(r,g)-dT_A(r,f)$，其中 $T_A$ 为 Ahlfors–Shimizu 面积特征。因此得到如下精确差式及统一界：
$$
\boxed{T_A(r,R\circ f)-dT_A(r,f)=
\frac1{2\pi}\int v_R(f(re^{i\theta}))d\theta-v_R(f(0)),}
$$
$$
|T_A(r,R\circ f)-dT_A(r,f)|\le 2\|v_R\|_\infty.
$$
第133章已证 $T=T_A+O(1)$ 对一切 $r\ge1$ 成立，于是
$$
\boxed{T(r,R\circ f)=d\,T(r,f)+O_{R,f}(1).}
$$
该结论不要求 $f$ 有限阶，也无须排除异常半径。当 $d=1$ 时，即恢复第136章的 Möbius 变换特征有界差。对于 $R(w)=w^d$，直接由 $m(r,f^d)=d\,m(r,f)$ 及 $N(r,f^d)=dN(r,f)$ 可知此特例中余项为零。

## 138.4 有理复合的增长阶不变性与计数函数恒等式

若 $f$ 是超越亚纯函数，则第133章 $T(r,f)/\log r\to+\infty$，代入复合公式说明 $R\circ f$ 仍超越。对于任意非恒定 $f$，由第132章有理函数特征的对数首项及第133章超越情形的特征增长，均知 $T(r,f)\to\infty$。因此 $T(r,R\circ f)/T(r,f)\to d$，故 $\log T(r,R\circ f)=\log T(r,f)+\log d+o(1)$。除以 $\log r$ 再取上极限，得到两函数的 Nevanlinna 阶 $\rho=\limsup_{r\to\infty}\log T(r,f)/\log r$ 相同，包括 $\rho=0$ 与 $\rho=+\infty$ 的情形。复合所产生的倍数作用于特征函数本身，而非其增长阶。 特别地，若 $f$ 本身是次数为 $e\ge1$ 的有理映射，则 $R\circ f$ 是有理函数，复合特征公式给 $T(r,R\circ f)=de\log r+O(1)$。再由第132章的有理函数特征首项公式，有 $\deg(R\circ f)=de$，即球面有理映射的次数乘法性。

设 $b$ 为任意固定球面目标，$a_1,\dots,a_m$ 为 $R^{-1}(b)$ 的不同点，$e_i$ 为各自局部重数，$\sum e_i=d$。若 $z_0$ 是 $f$ 取球面值 $a_i$ 的局部 $k$ 重原像（$a_i=\infty$ 时即为 $k$ 阶极点），则采用适当源、靶球面坐标，$R\circ f$ 取 $b$ 的局部重数为 $e_i k$：两个局部幂函数首项相复合，最低非零幂指数相乘。不同目标 $a_i$ 的原像互不相交。因此包括原点规范的积分计数有精确恒等式
$$
\boxed{N(r,b;R\circ f)=\sum_{i=1}^m e_i N(r,a_i;f),\qquad
\overline N(r,b;R\circ f)=\sum_{i=1}^m\overline N(r,a_i;f).}
$$
第一式刻画局部重数的乘法关系。第二式仅计数不同原像点，故不再乘以 $e_i$。这种差异使有理复合可能改变普通亏值和截断亏值之间的关系；下一章将研究相应的总量约束及达到上界的例子。

## 习题

<div data-mb-exercise="ch138-ex01">

证明非恒定有理映射任意球面目标的计重原像数等于次数，包含无穷处的局部重数。

</div>
<div data-mb-exercise="ch138-ex02">

证明 $v_R$ 在整个球面光滑有界，并计算其有限坐标上的 Laplace。

</div>
<div data-mb-exercise="ch138-ex03">

证明面积特征的准确差式，推出 $T(r,R\circ f)=dT(r,f)+O(1)$。

</div>
<div data-mb-exercise="ch138-ex04">

证明有理复合保持超越性及 Nevanlinna 阶，并核对 $R(w)=w^d$ 时精确比例。

</div>
<div data-mb-exercise="ch138-ex05">

证明复合的两种积分计数恒等式，说明截断计数为何无局部重数因子。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十八章)
