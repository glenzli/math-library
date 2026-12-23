# 第十二章　撞墙后反回一部分，热方程的边界条件怎样变

上一章的墙直接规定入射密度，走到墙边的粒子并不会被保留。若墙几乎把碰到它的粒子都反回去，只放走一小部分，端点就不必紧贴外侧给定的密度。这个「一小部分」有三个相对的刻度：比扩散小参数大、跟它同阶、比它小，留下来的宏观边界行为各不相同。本章先从入射与出射的两条数值读出精确交换通量，再选择能匹配 Robin 条件的反射概率；这样瞬态比较时，上一章进入的边界误差不再凭空出现。

## 12.1 从反回比例到宏观交换系数

沿用[第十一章](11_two_velocity_inflow_and_diffusion_boundaries.md)的 $0<x<L$、速度 $v/\varepsilon$ 和切换参数 $\nu$。总密度 $\rho=f_++f_-$，向右通量 $j=(v/\varepsilon)(f_+-f_-)$，满足
$$
\rho_t+j_x=0,\qquad \varepsilon^2 j_t+v^2\rho_x=-\nu j,\qquad D=v^2/\nu .
$$
在端点 $b=0,L$，规定反射比例 $r_b\in[0,1]$ 与外储库总密度 $g_b$，入射群与出射群满足
$$
f_{\mathrm{in}}=r_b f_{\mathrm{out}}+(1-r_b)g_b/2 .
$$
以 $J_0=-j(t,0)$、$J_L=j(t,L)$ 表示两侧的向外通量，负值表示从相应储库补进来。

**命题 12.1（精确交换边界）。** 该入射律恰等价于
$$
J_b=\kappa_{\varepsilon,b}\big(\rho(t,b)-g_b\big),
\qquad
\kappa_{\varepsilon,b}=\frac v\varepsilon\,\frac{1-r_b}{1+r_b}.
$$
反过来，任给固定 $\kappa_b\ge0$，取 $\varepsilon\kappa_b\le v$，可以用
$$
r_b=\frac{v-\varepsilon\kappa_b}{v+\varepsilon\kappa_b}
$$
使 $\kappa_{\varepsilon,b}=\kappa_b$ 精确成立。

**证明。** 每个端点都有 $f_{\rm out}=(\rho+\varepsilon J_b/v)/2$、$f_{\rm in}=(\rho-\varepsilon J_b/v)/2$；左右差别都包含在 $J_b$ 的符号里。代入入射律并整理，得 $(1+r_b)\varepsilon J_b/v=(1-r_b)(\rho-g_b)$，因为 $1+r_b>0$，可除并反解。给出的 $r_b$ 在所列条件下属于 $[0,1]$，代回即得精确匹配。

是否趋近储库值，不能只看 $r_b$ 是否趋于 $1$。如果 $(1-r_b)/\varepsilon\to+\infty$，$\kappa_{\varepsilon,b}\to+\infty$，但还要控制端点通量才能推出 $\rho(t,b)-g_b\to0$。如果 $1-r_b=c\,\varepsilon+o(\varepsilon)$，$c>0$，则 $\kappa_{\varepsilon,b}\to vc/2$，即有限交换的临界尺度。如果 $1-r_b=o(\varepsilon)$，交换系数趋于零，但推断通量趋零同样要有端点密度差的相应控制。纯反射 $r_b=1$ 则在每个 $\varepsilon$ 上精确给零通量。

## 12.2 稳态阻力是两侧和中间的和

**命题 12.2（两端有交换时的稳态）。** 假设 $g_b$ 常值，$\kappa_{\varepsilon,0},\kappa_{\varepsilon,L}>0$。稳态唯一，且
$$
j=\frac{g_0-g_L}{L/D+\kappa_{\varepsilon,0}^{-1}+
                               \kappa_{\varepsilon,L}^{-1}},
\qquad
\rho(x)=g_0-\frac{j}{\kappa_{\varepsilon,0}}-\frac{jx}{D}.
$$
若恰一侧 $\kappa_{\varepsilon,b}=0$，稳态通量为零，密度恒等于另一侧储库密度；若两侧均为零，任意常密度配零通量都是稳态。

**证明。** 稳态方程给 $j$ 恒定、$\rho'=-j/D$，而两端交换条件给 $\rho(0)=g_0-j/\kappa_{\varepsilon,0}$、$\rho(L)=g_L+j/\kappa_{\varepsilon,L}$。用 $\rho(L)-\rho(0)=-Lj/D$ 联系两端，就得到式子；反代可检查它确实满足所有方程，由线性剖面的唯一性得稳态唯一。若有一侧不交换，恒定通量只能为零，接着由另一侧有无交换分别得到所述两种情形。纯给定入射对应 $r_b=0$，此时边界阻力 $1/\kappa_{\varepsilon,b}=\varepsilon/v$，乘 $D$ 正是第十一章的外推长度。

## 12.3 交换律精确匹配时的扩散比较

设以命题 12.1 的参数精确匹配两个固定的 $\kappa_b$。设 $u$ 是光滑热方程解，记 $q=-D u_x$，要求 $u_t+q_x=0$，并在端点满足 $n_b q=\kappa_b(u-g_b)$，其中 $n_0=-1,n_L=1$。允许 $g_b$ 随时间变动，只要比较解与真解满足所需的初边相容性、空间迹和求导条件。

**定理 12.3（匹配 Robin 边界的误差能量）。** 对够光滑的真解，设 $w=\rho-u$、$z=j-q$，记
$$
E(t)=\frac12\left(\|w(t)\|_2^2+\frac{\varepsilon^2}{v^2}\|z(t)\|_2^2\right).
$$
对所有 $t$ 在比较区间内，
$$
E(t)+\frac{\nu}{2v^2}\int_0^t\|z\|_2^2ds
+\sum_{b=0,L}\kappa_b\int_0^t|w(s,b)|^2 ds
\le E(0)+\frac{\varepsilon^4}{2\nu v^2}\int_0^t\|q_t\|_2^2 ds .
$$
所以若 $E(0)=O(\varepsilon^4)$、参考解的时间积分固定有界，则密度的 $\sup_{0\le t\le T}\|w(t)\|_2$ 和通量的 $\|z\|_{L^2((0,T)\times(0,L))}$ 均为 $O(\varepsilon^2)$。

**证明。** 从原方程减去参考方程，用 $v^2u_x=-\nu q$，得到
$$
w_t+z_x=0,\qquad
\varepsilon^2 z_t+v^2w_x=-\nu z-\varepsilon^2 q_t .
$$
边界因为完全匹配，恰有 $n_b z=\kappa_b w$。分别以 $w$、$z/v^2$ 乘误差方程积分，两个交叉项并成边界项 $\sum_b n_b z(b)w(b)=\sum_b\kappa_b |w(b)|^2$。所以
$$
E'+\frac{\nu}{v^2}\|z\|_2^2+\sum_b\kappa_b|w(b)|^2
=-\frac{\varepsilon^2}{v^2}\int q_t z\,dx .
$$
用 Young 不等式将右端界为 $\nu\|z\|_2^2/(2v^2)+\varepsilon^4\|q_t\|_2^2/(2\nu v^2)$ 并积分。末尾的误差阶数来自能量和耗散积分各自的非负性；这里并未把时间积分的通量误差换成同阶的逐时刻通量误差。

## 习题

<div data-mb-exercise="ch12-ex01">

**习题 12.1。** 当 $1-r_\varepsilon=c\varepsilon^\alpha$（固定 $c>0,\alpha>0$）时，求 $\kappa_\varepsilon$ 的首阶；分别解释 $\alpha<1,\alpha=1,\alpha>1$ 对应的交换极限。

</div>

<div data-mb-exercise="ch12-ex02">

**习题 12.2。** 取 $L=v=\nu=1$，$g_0=3,g_L=0$，匹配 $\kappa_0=2,\kappa_L=1$。求反射比例、稳态通量与密度；分别核对两个墙的符号。

</div>

<div data-mb-exercise="ch12-ex03">

**习题 12.3。** 若左墙全反射、右墙与密度 $g_L$ 的储库交换，求稳态。若两墙均全反射，说明哪个初始量会随时间保留，并据此找可能的常值稳态。

</div>

<div data-mb-exercise="ch12-ex04">

**习题 12.4。** 若参考解用固定的 $\kappa_b>0$，真解边界却用 $\kappa_{\varepsilon,b}=\kappa_b+O(\varepsilon)$，而储库数据相同，写出误差边界式。假设 $\int_0^T |u(t,b)-g_b(t)|^2dt$ 有界，用能量方法找出这个系数差进入能量的阶数。

</div>

<div data-mb-exercise="ch12-ex05">

**习题 12.5。** 在精确匹配情形，若初始密度恰为参考值，而初始通量之差仅有一致有界的 $L^2$ 范数，定理 12.3 直接给怎样的密度误差阶？它能否给定理中较好阶数所需的初态准备方式？

</div>
