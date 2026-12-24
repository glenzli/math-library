# 第二十五章　点源的回声、边界斜率与两套 Airy 谱

只知道本征值还不足以回答一个具体的问题：在半直线上的某点放入源，别处的响应有多少？左边的解负责满足边界，右边的解负责衰减，它们只需在源点接起来，导数跳跃便定出系数。若把边界从归零改成指定斜率与函数值的比例，同一条衰减曲线会给出另一套谱，两套数值有严格的交错。

## 25.1 把两条齐次解接成点源核

沿用[上一章](24_airy_half_line_eigenbasis_and_norming_constants.md)的 $a_\lambda(x)=\operatorname{Ai}(x-\lambda)$。对不在 Dirichlet 谱上的实 $\lambda$，令 $v_\lambda$ 为同一方程 $-v''+xv=\lambda v$ 的解，初值 $v_\lambda(0)=0,v_\lambda'(0)=1$。它与 $a_\lambda$ 的 Wronskian 是常数；在零处计算为
$$
 v_\lambda a_\lambda'-v_\lambda'a_\lambda=-a_\lambda(0).
$$
以 $x_< =\min(x,y)$、$x_> =\max(x,y)$ 记小、大两个变量。设
$$
 G_D(x,y;\lambda)=
 \frac{v_\lambda(x_<)a_\lambda(x_>)}{a_\lambda(0)}.
 \tag{25.1}
$$

**命题 25.1（Green 核与本征投影）。** 对 $f$ 紧支光滑，$u(x)=\int_0^\infty G_D(x,y;\lambda)f(y)\,\mathrm dy$ 是 Dirichlet 方程 $(A_D-\lambda)u=f$ 的解；在 $\lambda_n$ 处有
$$
 \lim_{\lambda\to\lambda_n}(\lambda_n-\lambda)G_D(x,y;\lambda)
       = e_n(x)e_n(y).
 \tag{25.2}
$$

**证明。** 核在 $x=y$ 连续；对 $x$ 求导后，右极限减左极限恰是 Wronskian 除以 $a_\lambda(0)$，等于 $-1$。于是 $-\partial_x^2$ 的点质量项是正的 $\delta_y$。离开点源，两边都满足齐次方程。左端自动归零，且当 $x$ 大过 $f$ 的支撑时，积分只是 $a_\lambda(x)$ 的一个常数倍，所以属于上一章的能量空间。由该章的本征基且 $\lambda$ 不在谱中，解唯一。

在本征值 $\lambda_n$ 处，
$v_{\lambda_n}(x)=a_{\lambda_n}(x)/a_{\lambda_n}'(0)$，因为两者符合相同初值。参数靠近 $\lambda_n$ 时，初值解连续依赖参数；而分母 $a_\lambda(0)=-(\lambda-\lambda_n)a_{\lambda_n}'(0)+o(|\lambda-\lambda_n|)$。代入 (25.1)，再用归一化式 (24.3) 得 (25.2)。$\square$

注意使用 $(A_D-\lambda)^{-1}$ 时，极点前易读的写法是 $(\lambda_n-\lambda)^{-1}$；若坚持用 $(\lambda-\lambda_n)^{-1}$ 作为基底，留数则是本征投影的负号。

## 25.2 右端的衰减要求给出一条边界斜率函数

对 $\operatorname{Ai}(-\lambda)\ne0$，定义
$$
 w_\lambda(x)=a_\lambda(x)/a_\lambda(0),\qquad
 m(\lambda)=w_\lambda'(0)=\frac{\operatorname{Ai}'(-\lambda)}
                               {\operatorname{Ai}(-\lambda)} .
$$
$w_\lambda(0)=1$，所以 $m$ 是右端要求平方可积时，边界值为一对应的向右导数。由 (24.5) 得
$$
 m(\lambda)-m(\mu)=(\lambda-\mu)
              \int_0^\infty w_\lambda(x)w_\mu(x)\,\mathrm dx.
 \tag{25.3}
$$
直接微分比值并用 Airy 方程，也可得到
$$
 m'(\lambda)=\lambda+m(\lambda)^2
             =\int_0^\infty w_\lambda(x)^2\,\mathrm dx>0 .
 \tag{25.4}
$$
最后的等号正是 (24.4) 除以 $a_\lambda(0)^2$。即使有 $\lambda<0$，这个导数仍为正，并不是只从 $\lambda+m^2$ 的外观猜的。

## 25.3 通过斜率方程排列 Robin 振型

考虑 Robin 边界 $u'(0)=\beta u(0)$，这里导数朝区间内部，即沿 $x$ 增加的方向，而不是外法线导数。对应形式在 $H^1(0,\infty)\cap L^2((0,\infty),x\,\mathrm dx)$ 上为 $q_\beta(u,v)=q(u,v)+\beta u(0)v(0)$。它下有界：由分部积分或沿远处函数值趋零的序列积分，$|u(0)|^2\le2\|u\|_2\|u'\|_2$，故可用 Young 不等式吸收一部分导数平方。添上足够大的 $L^2$ 项后，得到与上一章类似的完备范数和紧预解算子。由弱方程先恢复内点 ODE，再由左端分部积分，边界项 $(-u'(0)+\beta u(0))v(0)$ 必须为零，正给出指定符号。

**定理 25.2（Robin 谱的交错与移动）。** 对每个有限实 $\beta$，Robin 谱由 $m(\lambda)=\beta$ 给出，且在
$$
 (-\infty,\lambda_1),\quad
 (\lambda_1,\lambda_2),\quad
 (\lambda_2,\lambda_3),\quad\ldots
 \tag{25.5}
$$
每个区间各有一个解，无其他解。对每条支 $\lambda(\beta)$，
$$
 \frac{\mathrm d\lambda}{\mathrm d\beta}
       =\frac{1}{\lambda(\beta)+\beta^2}>0 .
 \tag{25.6}
$$

**证明。** 任何本征函数在右端只有 $a_\lambda$ 一个方向。若 $a_\lambda(0)=0$ 且满足有限的 Robin 条件，必有 $a_\lambda'(0)=0$，违反初值唯一性。其余参数的 Robin 条件就是 $m=\beta$，每个解反过来给出本征函数。由简单零点的局部展开，$m(\lambda)=-1/(\lambda-\lambda_n)+O(1)$，于每个间隙左端趋负无穷、右端趋正无穷。第一个间隙的远左端由[第二十章](20_airy_contour_and_positive_axis_asymptotics.md)的导数比值渐近知 $m(\lambda)\sim-\sqrt{-\lambda}$，同样趋负无穷。严格单调性 (25.4) 完成计数，隐函数求导直接给 (25.6)。$\square$

若 $\lambda$ 同时避开两套谱，Robin 的核也可从 Dirichlet 核只加一项得到：
$$
 G_\beta(x,y;\lambda)=G_D(x,y;\lambda)
          +\frac{w_\lambda(x)w_\lambda(y)}{\beta-m(\lambda)} .
 \tag{25.7}
$$
在 $x=0$，Dirichlet 核值为零，而它的导数为 $w_\lambda(y)$（对 $y>0$）。代入便验证新增项恰好补齐 Robin 边界，且它不改变点源处的导数跳跃。这是一次秩一的响应变化，不是将整座解算器换掉。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　把边界改为斜率为零。** 证明 Neumann 本征值由 $\operatorname{Ai}'(-\lambda)=0$ 给出。说明最低一个是正的，及它与所有 Dirichlet 本征值的交错位置。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　核修正的分母为什么不是相反的号。** 从 (25.1) 出发，求使 $G_D(x,y;\lambda)+C w_\lambda(x)w_\lambda(y)$ 满足 Robin 条件的系数 $C$。同时说明为何原有源的大小不变。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　移动边界，哪一个振型变得最多。** 对 Robin 支 $\lambda(\beta)$，令 $u_\beta$ 是归一化的本征函数。证明 $\mathrm d\lambda/\mathrm d\beta=|u_\beta(0)|^2$，并据此比较边界值的大小与频移灵敏度。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　边界足够吸引时，最低本征值靠近多少。** 设最低 Robin 本征值为 $\lambda_{\beta,1}$，用第二十章给出的导数比值
$$
 \operatorname{Ai}'(t)/\operatorname{Ai}(t)
          =-\sqrt t-1/(4t)+O(t^{-5/2}),\qquad t\to+\infty
$$
证明 $\beta\to-\infty$ 时
$$
 \lambda_{\beta,1}=-\beta^2+\frac{1}{2|\beta|}+O(|\beta|^{-4}).
$$

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　缩放线性势时，Robin 参数不能原封不动。** 若把势改成 $cx$，其中 $c>0$，又保持原变量中的边界系数 $\beta$，求在单位斜率变量中的边界系数、以及本征值如何缩放。

</div>
