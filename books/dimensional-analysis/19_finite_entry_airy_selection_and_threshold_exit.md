# 第十九章　有限初值如何选中 Airy 支，有限阈值何时跨过

从无限远过去贴近吸引支，是一种方便的选解。真正的初值常给在某个固定负参数上，而真正的退出也常定义为“某个量到达一个有限值”。这两次替换带来的误差不是同一量级：远处的初值误差会在选根过程中指数压缩；用一个有限阈值代替极点，却会带来可计算的代数提前量。

## 19.1 负参数处的一整段初值选中近似同一支

固定 $T_0>0$ 与 $0<\kappa_{\min}\le\kappa_{\max}$，在[第十八章](18_dynamic_saddle_node_scaling_and_airy_delay.md)的方程（18.1）上取输入时刻 $t_{\mathrm{in}}=-T_0$，允许初值满足
$$
-\kappa_{\max}\sqrt{T_0}\le x(t_{\mathrm{in}})\le-\kappa_{\min}\sqrt{T_0}.
\tag{19.1}
$$
令 $T=T_0\epsilon^{-2/3}$，则起点在 $s=-T$；记归一化起点为 $y_{\mathrm{in}}=\epsilon^{-1/3}x(t_{\mathrm{in}})$，所以 $y_{\mathrm{in}}/\sqrt T$ 位于固定的负区间。以下用 $c$ 表示 Airy 增长解混入的系数，与初值区间常数分开。

**命题 19.1（指数选支）。** 对足够小的 $\epsilon$，对应线性解可归一化为 $u(s)=\operatorname{Ai}(-s)+c\operatorname{Bi}(-s)$，且
$$
c=\frac{\operatorname{Ai}'(T)-y_{\mathrm{in}}\operatorname{Ai}(T)}
{y_{\mathrm{in}}\operatorname{Bi}(T)-\operatorname{Bi}'(T)},
\qquad
|c|\le C\exp\!\left(-\frac{4T_0^{3/2}}{3\epsilon}\right)
\tag{19.2}
$$
对（19.1）中的初值均匀成立。$C$ 可依赖固定的初值区间常数及 $T_0$，但不随 $\epsilon$ 变大。

**证明。** 在 $s=-T$ 处，$y=-u'/u$ 等于 Airy 函数对它们自变量的导数之比。因此把 $y_{\mathrm{in}}$ 代入、交叉相乘，得到式（19.2）的第一个关系。由第十八章（18.4），$\operatorname{Bi}'(T)/\operatorname{Bi}(T)\sim\sqrt T$，而 $y_{\mathrm{in}}$ 在 $-\sqrt T$ 的固定比例范围内；故分母不可能为零，且其绝对值至少为正的常数乘 $\sqrt T\operatorname{Bi}(T)$。同理分子绝对值至多为常数乘 $\sqrt T\operatorname{Ai}(T)$。若线性解纯为增长支，就需要 $y_{\mathrm{in}}=\operatorname{Bi}'(T)/\operatorname{Bi}(T)>0$，也已排除。最后两 Airy 函数的比值按（18.4）以 $\exp(-4T^{3/2}/3)$ 衰减，代入 $T^{3/2}=T_0^{3/2}/\epsilon$ 即证。

**命题 19.2（第一极点连续地移位）。** 设 $s_*$ 是上述线性解在起点 $s=-T$ 之后的第一零点，$\alpha$ 是第十八章的常数。对足够小的 $\epsilon$，该零点存在、简单，且 $s_*=\alpha+O(|c|)$。在慢变量中，$t_{\mathrm{pole}}=\epsilon^{2/3}s_*$。

**证明。** 第一步是排除起点到零参数之间的意外零点。写 $z=-s$，在 $-T\le s\le0$ 上两 Airy 函数均为正。若 $c\ge0$，则无零点。若 $c<0$，使用标准 Wronskian
$$
W(\operatorname{Ai},\operatorname{Bi})
=\operatorname{Ai}\operatorname{Bi}'-\operatorname{Ai}'\operatorname{Bi}
=1/\pi
$$
（参见 [NIST DLMF §9.2](https://dlmf.nist.gov/9.2.iv)）。所以 $\operatorname{Bi}(z)/\operatorname{Ai}(z)$ 随 $z$ 严格增大，随 $s$ 增大而减小。在起点由（19.2）可化简
$$
1+c\frac{\operatorname{Bi}(T)}{\operatorname{Ai}(T)}
=\frac{\operatorname{Ai}'(T)/\operatorname{Ai}(T)
       -\operatorname{Bi}'(T)/\operatorname{Bi}(T)}
       {y_{\mathrm{in}}-\operatorname{Bi}'(T)/\operatorname{Bi}(T)}
>0 .
$$
分子负由 Wronskian 与正值性质得到，分母对大 $T$ 由输入条件为负。因为 $c<0$，$1+c\operatorname{Bi}(-s)/\operatorname{Ai}(-s)$ 以后只会增大，故该段没有零点。

再取一个固定的小区间围住 $\alpha$。在 $[0,\alpha)$ 去掉该区间之后，$\operatorname{Ai}(-s)$ 紧致地远离零，$c\operatorname{Bi}(-s)$ 足够小时不会产生零点。在围住 $\alpha$ 的区间，$\operatorname{Ai}(-s)$ 的导数在中心非零，隐函数定理给唯一近邻零点 $s_*(c)=\alpha+O(|c|)$；必要时缩小固定区间，导数不变号，因而没有第二个零点。前两段已排除更早零点，故这确为第一零点，也是第一极点。

当开始给初值的时刻随 $\epsilon$ 一起挪进 $t=O(\epsilon^{2/3})$ 的区间，$T$ 不再趋于无穷，（19.2）的指数小结论就不能照用。最好先明确初值条件，再使用 Airy 常数。

## 19.2 固定阈值早于极点，首差一个 $\epsilon/h$

固定 $h>0$。这里定义退出为第一次达到 $x=h$，记作 $t_h$。这是对这条精确方程约定的有限阈值，而非额外建立的物理幅值规则。

**定理 19.3（固定阈值修正）。** 在（19.1）的条件下，$t_h$ 对小 $\epsilon$ 存在且唯一。在 $h$ 固定时，
$$
t_{\mathrm{pole}}-t_h=\frac{\epsilon}{h}+O(\epsilon^{5/3}/h^3).
\tag{19.3}
$$
从而
$$
t_h=\alpha\epsilon^{2/3}-\frac{\epsilon}{h}
 +O(\epsilon^{5/3}/h^3)
 +O\!\left(\epsilon^{2/3}e^{-4T_0^{3/2}/(3\epsilon)}\right).
\tag{19.4}
$$

**证明。** 起点的 $y$ 为负。在 $s<0$ 时，若 $y$ 从负值第一次到达零点，导数应非负；（18.2）却给 $y'=s<0$，矛盾。因此不能在 $s<0$ 取到正阈值。$s>0$ 时 $y'=s+y^2>0$，故解严格递增。由命题 19.2，它在 $s_*$ 左侧趋于正无穷，因此必恰好一次达到 $H=h\epsilon^{-1/3}$。

令 $\Delta=s_*-s$。由于 $u''(s_*)=-s_*u(s_*)=0$，而 $u'(s_*)$ 非零，Taylor 展开给
$$
u(s_*-\Delta)=-u'(s_*)\Delta+O(\Delta^3),\qquad
u'(s_*-\Delta)=u'(s_*)+O(\Delta^2).
$$
$c$ 足够小时，$s_*$ 附近各阶导数有固定界，$|u'(s_*)|$ 也一致远离零，故误差可对初值均匀取。相除得到 $y(s_*-\Delta)=\Delta^{-1}+O(\Delta)$。在 $y=H$ 处，因 $H\to\infty$ 且解在远离极点的紧区间上有界，$\Delta\to0$；该式先给 $\Delta\sim H^{-1}$，再将 $H\Delta=1+O(\Delta^2)$ 改写成 $\Delta=H^{-1}+O(H^{-3})$。乘 $\epsilon^{2/3}$ 就是（19.3）。最后由（19.2）和命题 19.2 代入极点时刻，得到（19.4）。

若阈值改成 $h=\epsilon^{1/3}H_0$ 且 $H_0>0$ 固定，归一化阈值不再趋于无穷，便没有理由只用极点旁展开。此时领先常数由 $y_*(s)=H_0$ 的首次正时间交点决定，而不是单纯由极点常数减去一个渐近小量决定。

## 习题

<div data-mb-exercise="ch19-ex01">

在固定负时刻恰取冻结吸引根作初值，即 $y_{\mathrm{in}}=-\sqrt T$。利用（18.4）和（19.2）求 $c$ 的带符号渐近首项。

</div>

<div data-mb-exercise="ch19-ex02">

把开始时刻改成 $t_{\mathrm{in}}=-\epsilon^{2/3}T$，其中 $T>0$ 固定。说明怎样选归一化初值，使解含一个固定、很小但非零的 $c$，从而有限入口误差不再随 $\epsilon$ 指数缩小。

</div>

<div data-mb-exercise="ch19-ex03">

取 $\epsilon=10^{-6}$、固定 $h=1/2$。保留（19.4）的前两项，给出退出慢参数的近似值；分别写出极点值的主项与阈值造成的提前量。

</div>

<div data-mb-exercise="ch19-ex04">

求 $s_*'(0)$，其中 $s_*(c)$ 是附近的零点。用 Wronskian 判定它的符号，并解释正的增长支系数对极点位置的首阶影响。

</div>

<div data-mb-exercise="ch19-ex05">

对 $\epsilon x'=a t+b x^2$（$a,b>0$），沿第十八章选定的进入支求固定阈值 $h>0$ 的退出时刻前两项。说明哪一个系数直接决定有限阈值的提前量。

</div>
