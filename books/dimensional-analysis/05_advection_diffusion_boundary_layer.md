# 第五章　扩散趋弱时，为什么梯度反而变大

把一段直管的左端浓度维持在一个值，右端又维持在另一个值，液体从左往右缓慢流动。让扩散变弱后，管内大部分位置会更接近左端浓度，右端条件却不可能消失。两个描述同时成真，需要右端附近出现一条越来越薄、变化越来越快的区带。这次的尺度不由一个随时间扩展的分布选出，而是由稳定输运和端点条件共同决定。

## 5.1 哪个无量纲数控制出口

设物理位置 $X\in[0,L]$，速度 $U>0$ 恒定，线性扩散系数 $D>0$ 恒定。设标量浓度为 $c(X)$，单位体积源项为 $S(X)$，则稳态方程为
$$
-Dc''(X)+U c'(X)=S(X).
$$
$[U]=\mathsf L/\mathsf T$、$[D]=\mathsf L^2/\mathsf T$，$[S]$ 为浓度量纲除以时间。设 $C_*>0$ 是所选浓度单位，定义无量纲位置 $x=X/L$、浓度 $u(x)=c(Lx)/C_*$、源项 $g(x)=LS(Lx)/(UC_*)$。若两端的无量纲浓度给定为 $a,b\in\mathbb R$，问题成为
$$
\mathcal A_\varepsilon u:=-\varepsilon u''+u'=g,\qquad
u(0)=a,\quad u(1)=b,\qquad
\mathrm{Pe}=\frac{UL}{D},\quad \varepsilon=\frac1{\mathrm{Pe}}.
$$
$\mathrm{Pe}$ 是 Péclet 数。若形式上设 $\varepsilon=0$，方程只余一阶，保留左端条件后就无法普遍施加右端条件。看右端附近宽度为 $\ell$ 的物理区带，两个导数项的大小比约为 $D/(U\ell)$；要在区带内恢复二阶项，需令 $\ell$ 与 $D/U=\varepsilon L$ 同量级。

## 5.2 无源时，厚度可以从精确解读出来

**定理 5.1（无源边界层）。** 对 $\varepsilon>0$，令
$$
r_\varepsilon=e^{-1/\varepsilon},\qquad
H_\varepsilon(x)=\frac{e^{(x-1)/\varepsilon}-r_\varepsilon}{1-r_\varepsilon}\quad(0\le x\le1).
$$
当 $g=0$ 时唯一经典解为 $u_\varepsilon(x)=a+(b-a)H_\varepsilon(x)$。若 $a\ne b$，$u_\varepsilon$ 在每个 $[0,1-\delta]$ 上一致趋于 $a$（$0<\delta<1$），但 $\|u_\varepsilon-a\|_\infty=|b-a|$。以 $s=(1-x)/\varepsilon$ 放大出口附近，在整个 $0\le s\le1/\varepsilon$ 上都有
$$
\left|u_\varepsilon(1-\varepsilon s)-\bigl(a+(b-a)e^{-s}\bigr)\right|
\le |b-a|\,r_\varepsilon.
$$
此外，对任意固定 $1\le p<\infty$，
$$
\lim_{\varepsilon\downarrow0}
\varepsilon^{-1/p}\|u_\varepsilon-a\|_{L^p(0,1)}
=|b-a|\,p^{-1/p}.
$$

**证明。** 齐次方程给出 $u''=u'/\varepsilon$，所以所有解是常数和 $e^{x/\varepsilon}$ 的线性组合。代入两个不同端点得到所示式子及唯一性。$0\le H_\varepsilon\le1$，且在 $[0,1-\delta]$ 上
$$
H_\varepsilon(x)\le\frac{e^{-\delta/\varepsilon}}{1-r_\varepsilon}.
$$
于是得到内区的一致收敛和整个区间上的最大偏差。在出口变量中，
$$
H_\varepsilon(1-\varepsilon s)-e^{-s}
=-\frac{r_\varepsilon(1-e^{-s})}{1-r_\varepsilon}.
$$
由 $e^{-s}\ge r_\varepsilon$ 可知偏差绝对值不超过 $r_\varepsilon$。还可见 $0\le H_\varepsilon(1-\varepsilon s)\le e^{-s}$。把这段函数延伸为 $s>1/\varepsilon$ 时的零，得到在半轴上逐点趋于 $e^{-s}$ 的函数族。换元并用 $e^{-ps}$ 支配，得 $\varepsilon^{-1}\int_0^1 H_\varepsilon(x)^p\,dx\to\int_0^\infty e^{-ps}\,ds=1/p$。

虽然 $H_\varepsilon$ 在积分意义下只留下一个小量，其出口导数是
$$
u_\varepsilon'(1)=\frac{b-a}{\varepsilon(1-r_\varepsilon)}.
$$
因此在出口不能把扩散通量中的 $\varepsilon u_\varepsilon'$ 当成小量。无量纲总通量为 $u_\varepsilon-\varepsilon u_\varepsilon'=a-(b-a)r_\varepsilon/(1-r_\varepsilon)$，实际为常数。在右端，浓度值是 $b$，但总通量在 $\varepsilon\downarrow0$ 时趋于 $a$，差额正由出口梯度补足。相应的物理通量单位是 $UC_*$。

## 5.3 源项改变外部曲线，但同一层函数仍然可用

**定理 5.2（有源时的组合近似与全区间误差）。** 若 $g\in C^1[0,1]$，令
$$
v(x)=a+\int_0^x g(s)\,ds,\qquad d=b-v(1),\qquad
u_{\mathrm{app}}(x)=v(x)+dH_\varepsilon(x).
$$
边值问题有唯一经典解 $u_\varepsilon$，并且
$$
|u_\varepsilon(x)-u_{\mathrm{app}}(x)|
\le \varepsilon\|g'\|_\infty\,\bigl(x-H_\varepsilon(x)\bigr)
\qquad (0\le x\le1).
$$
特别地，$\|u_\varepsilon-u_{\mathrm{app}}\|_\infty\le\varepsilon\|g'\|_\infty$。当 $g$ 仿射、斜率等于常数 $\gamma$ 时，上面的带符号误差恰是 $\varepsilon\gamma(x-H_\varepsilon(x))$。

**证明。** 对连续 $g$，写 $q=u'$。由 $\mathcal A_\varepsilon u=g$ 有 $q'-q/\varepsilon=-g/\varepsilon$，乘上 $e^{-x/\varepsilon}$ 后积分，即可对每个给定的 $q(0)$ 构造唯一 $q$。再从左端积分得到 $u$。改变 $q(0)$ 所引起的 $u(1)$ 变化是该改变乘以正因子 $\int_0^1e^{s/\varepsilon}\,ds$，故恰有一个初斜率使右端值为 $b$。

若 $w\in C^2[0,1]$ 满足 $\mathcal A_\varepsilon w\ge0$ 且端点非负，则 $w\ge0$。确实，对任意 $\eta>0$，$\mathcal A_\varepsilon(w+\eta x)>0$，若 $w+\eta x$ 有负最小值，一定在内部；那里导数为零、二阶导数非负，导致 $\mathcal A_\varepsilon(w+\eta x)\le0$，矛盾。令 $\eta$ 下降到零，得到比较原理。

$u_{\mathrm{app}}$ 直接满足两端条件。由于 $v'=g$ 且 $\mathcal A_\varepsilon H_\varepsilon=0$，有
$$
\mathcal A_\varepsilon(u_\varepsilon-u_{\mathrm{app}})=\varepsilon g',\qquad
\mathcal A_\varepsilon(x-H_\varepsilon)=1 .
$$
$H_\varepsilon$ 凸且两端值为 $0,1$，故 $0\le x-H_\varepsilon(x)\le1$。对 $\varepsilon\|g'\|_\infty(x-H_\varepsilon)\pm(u_\varepsilon-u_{\mathrm{app}})$ 使用比较原理，得到逐点估计。若 $g'$ 为常数，$\varepsilon g'(x)\bigl(x-H_\varepsilon(x)\bigr)$ 和误差满足同一方程、同一组零端点条件，只能相等。

**例题 5.3（外解显著偏离出口条件）。** 取 $a=b=0$、$g(x)=1+x$。$v(x)=x+x^2/2$，而 $v(1)=3/2$，所以
$$
u_\varepsilon=x+\frac{x^2}{2}-\frac32 H_\varepsilon
+\varepsilon(x-H_\varepsilon).
$$
没有源项时边界层只是连接两个常数；这个例子中，它叠加在缓慢变化的浓度上。无论 $\varepsilon$ 多小，外部曲线在右端都需减掉 $3/2$，不能拿一个 $O(\varepsilon)$ 修正代替这个落差。令 $j=u_\varepsilon-\varepsilon u_\varepsilon'$，则 $j'=g$，所以 $j(1)-j(0)=3/2$，与扩散系数无关。全区间的浓度误差界和总量平衡检查，在这里测的是两件不同的事。

第三章的 $\sqrt{\kappa t}$ 和本章的 $D/U$ 都有长度量纲，但前者来自扩散在给定时间内铺开的范围，后者来自稳态输运和扩散在出口附近重新平衡。不能仅凭单位相同就将两个尺度互换。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（出口影响从哪里开始变得可见）。** 在定理 5.1 中取 $a\ne b$、$0<\theta<1$，求满足 $|u_\varepsilon(x)-a|\ge\theta|b-a|$ 的位置区间，并计算其物理长度。证明该长度除以 $D/U$ 后在 $\varepsilon\downarrow0$ 时趋于 $\log(1/\theta)$。再直接积分求 $\int_0^1H_\varepsilon(x)\,dx$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（把流向反过来）。** 现在 $U<0$、$S=0$，以 $\varepsilon=D/(|U|L)$ 无量纲化，边界浓度仍为 $a,b$。写出新的经典解、内区极限和边界层的位置。解释为什么不能在原式中只把旧的 $\varepsilon$ 改成负数而仍沿用原来的极限结论。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（扩散主导时，没有薄出口层）。** 令 $p=\mathrm{Pe}=1/\varepsilon$。证明在 $0<p\le1$ 时，一致地对 $x\in[0,1]$ 有
$$
H_\varepsilon(x)=x+\frac p2(x^2-x)+R_p(x),\qquad |R_p(x)|\le C p^2
$$
其中 $C$ 是可明确给出的有限常数。提示：用 $H_\varepsilon=(e^{px}-1)/(e^p-1)$，将分子分母同时展开到二阶，并保留分母的正下界。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（主要层消失，出口梯度仍可能变）。** 令 $g(x)=2x$、$a=0,b=1$。求 $u_\varepsilon$，比较它与外部解在一致范数中的差和在出口处的导数差。这能否说明全区间的导数也一致收敛？

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（网格必须看见这条层）。** 对定理 5.1 的无源问题，假设 $a\ne b$。用出口和它左边距离 $h$ 的点作差分近似出口导数，其中 $0<h\le1$。求差分与真实出口导数的比值，分别分析 $h/\varepsilon$ 趋于零、固定正数或无穷时的极限。

</div>
