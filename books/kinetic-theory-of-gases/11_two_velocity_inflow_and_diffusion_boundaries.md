# 第十一章　进出各测一边，热方程该用什么边界条件

在周期线上，没有粒子从边界进入或离开；把实验区换成一段线段后，就必须给出从左端向右走的密度和从右端向左走的密度。它们不是端点的总密度，因为从区间内部走出去的那一群仍由解决定。本章在最简双速模型里算出稳态端点的改正量，再用一条误差能量式说明：即使稳态修正很小，瞬态比较也要给边界输入单独留一笔预算。

## 11.1 入射条件只规定进入区间的速度

在 $0<x<L$ 上取 $v,\nu,L>0$，令尺度参数 $\varepsilon>0$。考虑第六、七章的双速模型在扩散尺度下的形式
$$
\partial_t f_\pm\pm\frac v\varepsilon\partial_x f_\pm
  =\frac{\nu}{\varepsilon^2}\left(\frac{f_++f_-}{2}-f_\pm\right).
\tag{11.1}
$$
在边界只给入射密度 $f_+(t,0)=a$、$f_-(t,L)=b$；这里 $a,b$ 取常数。记总密度 $\rho=f_++f_-$、宏观通量 $j=(v/\varepsilon)(f_+-f_-)$，并令 $D=v^2/\nu$、$\ell_\varepsilon=\varepsilon v/\nu$。加减两条方程得
$$
\rho_t+j_x=0,\qquad
\varepsilon^2 j_t+v^2\rho_x=-\nu j .
\tag{11.2}
$$
入射条件在这些变量里等价于
$$
\rho(t,0)+\varepsilon j(t,0)/v=2a,\qquad
\rho(t,L)-\varepsilon j(t,L)/v=2b .
\tag{11.3}
$$
两端都不是对 $\rho$ 和 $j$ 各给一个边界条件。只有在额外控制通量的情况下，才能从这两式判断极限下的端点密度。

## 11.2 稳态恰好是带外推长度的线性剖面

**命题 11.1（准确稳态及极限）。** 设 $m_\varepsilon=2(b-a)/(L+2\ell_\varepsilon)$。唯一稳态满足
$$
\rho_\varepsilon(x)=2a+(x+\ell_\varepsilon)m_\varepsilon,\qquad
j_\varepsilon=-D m_\varepsilon .
\tag{11.4}
$$
若 $a,b\ge0$，两群稳态密度也非负。对应的热方程 Dirichlet 稳态 $\rho_D(x)=2a+2(b-a)x/L$ 满足
$$
\|\rho_\varepsilon-\rho_D\|_\infty
       =\frac{2|b-a|\ell_\varepsilon}{L+2\ell_\varepsilon}.
\tag{11.5}
$$

**证明。** 在（11.2）中令时间导数为零，得到 $j$ 恒定，$j=-D\rho_x$，故 $\rho$ 是直线。式（11.3）化为
$\rho(0)-\ell_\varepsilon\rho_x(0)=2a$、$\rho(L)+\ell_\varepsilon\rho_x(L)=2b$；代入直线求得（11.4）。反过来，$f_\pm=(\rho\pm\varepsilon j/v)/2$ 恢复（11.1）和入射条件，故唯一。具体地，
$$
f_+(x)=a+\tfrac12 m_\varepsilon x,\qquad
f_-(x)=a+\tfrac12 m_\varepsilon(x+2\ell_\varepsilon).
$$
在 $0\le x\le L$，两个量都是 $a,b$ 按某个介于 $0,1$ 的权重形成的凸组合。将（11.4）减去 $\rho_D$，余项是 $2(b-a)\ell_\varepsilon(1-2x/L)/(L+2\ell_\varepsilon)$，取最大绝对值得（11.5）。

所谓外推长度，是指这条直线延长后，在 $-\ell_\varepsilon$、$L+\ell_\varepsilon$ 分别等于 $2a,2b$；并没有把物理区间加长。这里稳态的差异分布在整条线段上，不是一条指数衰减的边界层。瞬态下 $j_t$ 一般不为零，不能将这个静态 Robin 条件直接当成每个时刻的条件。

## 11.3 对瞬态近似，误差从边界和内部怎样进入

设 $u(t,x)$ 是 $\partial_t u=D u_{xx}$ 的光滑解，且 $u(t,0)=2a$、$u(t,L)=2b$，用
$$
f_{\pm,\mathrm{app}}=\tfrac12(u\mp\ell_\varepsilon u_x)
$$
构造一个近似的双速解。取足够光滑、初边数据相容的真解 $f_\pm$；以下估计在有这些导数与迹的时间段 $0\le t\le T$ 上成立。记 $e_\pm=f_\pm-f_{\pm,\mathrm{app}}$、$E_{\rm err}(t)=\tfrac12(\|e_+\|_2^2+\|e_-\|_2^2)$，空间范数取在 $(0,L)$ 上。

**定理 11.2（有明确入射代价的扩散比较）。** 对 $0\le t\le T$，
$$
\begin{aligned}
E_{\rm err}(t)\le E_{\rm err}(0)
 &+\frac{v\ell_\varepsilon^2}{8\varepsilon}
       \int_0^t\big(|u_x(s,0)|^2+|u_x(s,L)|^2\big)\,ds\\
 &+\frac{\ell_\varepsilon^2\varepsilon^2}{4\nu}
       \int_0^t\|u_{tx}(s,\cdot)\|_2^2\,ds .
\end{aligned}\tag{11.6}
$$
若右侧两个积分以 $T$ 为上限时有界，且 $E_{\rm err}(0)=O(\varepsilon)$，则总密度以 $O(\sqrt\varepsilon)$ 的 $L^2$ 误差在该时间段上一致趋向 $u$。这个估计没有宣称该速率最优。

**证明。** 将 $f_{\pm,\mathrm{app}}$ 代入（11.1），用热方程与 $D=v\ell_\varepsilon/\varepsilon$，得到左端减右端的残差 $R_\pm=\mp\ell_\varepsilon u_{tx}/2$。误差方程的源项是 $-R_\pm$。其入射误差分别是
$e_+(t,0)=\ell_\varepsilon u_x(t,0)/2$、
$e_-(t,L)=-\ell_\varepsilon u_x(t,L)/2$。
将误差方程乘自身后分量相加，对输运项作积分分部，得到
$$
\begin{aligned}
E_{\rm err}'(t)
 &+\frac{\nu}{2\varepsilon^2}\|e_+-e_-\|_2^2
  +\frac{v}{2\varepsilon}\big(|e_+(t,L)|^2+|e_-(t,0)|^2\big)\\
 &=\frac{v}{2\varepsilon}\big(|e_+(t,0)|^2+|e_-(t,L)|^2\big)
    +\frac{\ell_\varepsilon}{2}\int_0^L u_{tx}(e_+-e_-)\,dx .
\end{aligned}
$$
这条式子对实解写出；复解对内积取实部有同一估计。末项由 Cauchy–Schwarz 与 Young 不等式至多为
$\nu\|e_+-e_-\|_2^2/(4\varepsilon^2)+\ell_\varepsilon^2\varepsilon^2\|u_{tx}\|_2^2/(4\nu)$。
剩余左侧各项非负，可丢去；代入已知入射迹后积分即得（11.6）。最后 $f_{+,\mathrm{app}}+f_{-,\mathrm{app}}=u$，故 $\|\rho-u\|_2^2=\|e_++e_-\|_2^2\le4E_{\rm err}$。由于 $\ell_\varepsilon$ 与 $\varepsilon$ 成正比，前一积分项系数是 $O(\varepsilon)$，后一项是 $O(\varepsilon^4)$，结论成立。

同一个能量恒等式在没有残差、没有入射差的两真解之差上给 $E_{\rm err}'\le0$，也就证明了同一初边数据的光滑解唯一。这里的收敛是定量的比较估计，建立在简化双速与给定光滑热解的假设上；连续速度、多维边界和一般入射律需要另外分析。关于双速模型与热边界数据的配对，可对照 [KIT 出版的《Numerical Analysis of Lattice Boltzmann Methods》中 Goldstein–Taylor 模型一节](https://ksp.kit.edu/books/1851/files/4d4858d3-8661-4b5b-9714-ab264e1c0ed2.pdf#page=42)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**11.1** 取 $a=1,b=0,L=v=\nu=1$。求两群稳态密度与通量，核对入射值及非负性，并求 $\|\rho_\varepsilon-\rho_D\|_\infty$。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 若将（11.4）延伸到直线外，验证两个外推端点值。把稳态通量写成端点给定密度差 $2(a-b)$ 除以一个阻力，并将该阻力分解成区间内部和两端的贡献。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 对光滑的瞬态解，在（11.3）中允许 $a,b$ 随时间光滑变化。利用（11.2）消去端点上的 $j,j_t$，写出左右端点关于 $\rho$ 的动态条件，并核对稳态符号。

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 取 $a=b=a_0$、$u(t,x)=2a_0+B e^{-D(\pi/L)^2t}\sin(\pi x/L)$，其中 $B$ 为实常数。准确计算（11.6）中的边界积分，说明它虽随 $t$ 有界，却不会因两个端点的边界值相等而消失。

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 仍用本章的 $f_{\pm,\mathrm{app}}$，但把所有变量改为在长度 $L$ 上周期，热解同样光滑。若 $E_{\rm err}(0)=O(\varepsilon^4)$ 且 $\int_0^T\|u_{tx}\|_2^2ds$ 有界，求这个能量法给出的全状态 $L^2$ 误差阶，并解释与开端点比较时的差别。

</div>
