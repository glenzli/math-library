# 第十七章　光线擦得再近一点，为什么会多绕好几圈

离天体很远时，偏折角可以用冲击参数倒数的几个幂近似。但把最近半径推到光子圆轨附近，转折点就越来越不像一个普通的单根：积分接近临界时出现两重消失，光线会在一小段半径区间里扫过很大的方位角。本章把能显式积分的奇异项先拿出来，再检查余下的有限项，不把小半径差和小冲击参数差混为一谈。

## 17.1　单根正在变成双根

沿用[上一章](16_schwarzschild_weak_light_deflection_and_impact_parameter.md)的 $\Phi,\alpha,h,r_0,b$，并取 $b$ 从散射一侧下降到临界值 $b_c=3\sqrt3 M$。令
$$
\delta=2-3h=2\left(1-\frac{3M}{r_0}\right)>0,\qquad s=1-z .
$$
从 (16.1) 可准确改写为
$$
\frac{\Phi}{2}
=\int_0^1\frac{ds}{\sqrt{s[\delta+(1-\delta)s-hs^2]}}
=\int_0^1\frac{ds}{\sqrt{s(\delta+s)}}\,(1-\tau_\delta(s))^{-1/2},
\quad
\tau_\delta(s)=\frac{\delta s+h s^2}{\delta+s}.
\tag{17.1}
$$
因此 $\delta>0$ 时最小 $s$ 区间由 $\delta s$ 主导，正常地可积；到了 $\delta=0$，首项便变成 $s^2$，倒根号近似于 $1/s$，这才是对数的来源。

**命题 17.1（奇异项与连续剩余）。** 当 $\delta\downarrow0$ 时，
$$
\frac{\Phi}{2}
=\log\frac4\delta+
2\log\frac{2}{1+1/\sqrt3}+o(1).
\tag{17.2}
$$

**证明。** 把 (17.1) 拆成模型积分与余项：
$$
I_\delta^0=\int_0^1\frac{ds}{\sqrt{s(\delta+s)}}
=2\operatorname{arsinh}(\delta^{-1/2})
=\log(4/\delta)+o(1),
$$
其中换元 $s=\delta\sinh^2 v$，最后一式用 $\operatorname{arsinh}x=\log(x+\sqrt{1+x^2})$。为了控制余下的积分，取 $0<\delta\le1/2$。此时 $0<h\le2/3$，先有 $0\le\tau_\delta(s)\le s$，并且
$$
\tau_\delta(s)=h s+(1-h)\frac{\delta s}{\delta+s}
\le h+(1-h)\delta\le5/6 .
$$
函数 $v\mapsto(1-v)^{-1/2}$ 在 $[0,5/6]$ 上导数有界，所以余项被积函数的绝对值至多 $C s/\sqrt{s(\delta+s)}\le C$。因而支配收敛适用，给出
$$
\lim_{\delta\downarrow0}\bigl(\Phi/2-I_\delta^0\bigr)
=\int_0^1 \frac{(1-2s/3)^{-1/2}-1}{s}\,ds.
$$
令 $v=\sqrt{1-2s/3}$，则新的被积式连同微分为 $-2\,dv/(1+v)$。边界 $v$ 从一降到 $1/\sqrt3$，积分恰为 $2\log(2/(1+1/\sqrt3))$。这证明了 (17.2)；这里只对已经减去奇异项的函数取积分极限。

## 17.2　用冲击参数写，对数前面的二消失了

**定理 17.2（Schwarzschild 临界散射的偏折角）。** 令 $\epsilon=b/b_c-1>0$。当 $\epsilon\downarrow0$ 时，
$$
\alpha=-\log\epsilon+\log\!\bigl(216(7-4\sqrt3)\bigr)-\pi+o(1).
\tag{17.3}
$$

**证明。** 用 $r_0=3M/(1-\delta/2)$ 以及 $1-h=(1+\delta)/3$，可得
$$
\frac b{b_c}=\frac1{(1-\delta/2)\sqrt{1+\delta}},
\qquad
\epsilon=\frac38\,\delta^2+O(\delta^3).
$$
第二式可将第一式取对数得到：线性项抵消，二次项为 $\delta^2/8+\delta^2/4$，之后再取指数。于是 $-2\log\delta=-\log\epsilon+\log(3/8)+o(1)$。在 (17.2) 乘二得到 $\Phi$ 并减去 $\pi$；留下的非对数常数是
$$
\log16+\log(3/8)+4\log\frac{2}{1+1/\sqrt3}-\pi
=\log\!\bigl(216(7-4\sqrt3)\bigr)-\pi .
$$
最后一步只用 $(7+4\sqrt3)(7-4\sqrt3)=1$。冲击参数到临界值的距离是最近半径差的二次量，所以用 $\epsilon$ 描述发散时，不再保留以 $\delta$ 表示的对数系数二。

**例 17.3（同一角相位的连续绕行）。** 固定一个实数 $\beta$，对足够大的整数 $N$ 求 $b_N>b_c$ 使 $\Phi(b_N)=2\pi N+\beta$。上一章的严格单调性和 (17.3) 保证最多有一个解，且角度能任意大。连续性来自 (16.1)：在任意 $h$ 的闭内区间，$(1-hW(z))^{-1/2}$ 有统一上界，乘上可积因子即可用支配收敛。因此足够大的目标角都恰好取到一次。由 (17.3) 反解，
$$
\frac{b_N}{b_c}-1=216(7-4\sqrt3)\,e^{-2\pi N-\beta}(1+o(1)).
$$
相邻两条同相位的光线累计方位角多一圈，冲击参数距临界值的比便趋于 $e^{-2\pi}$。这只是在外侧回转的支上作角度比较；恰好 $b=b_c$ 的入射支不会再出射，不能替它指定有限散射角。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 证明 $(b_c/b)^2=1-3\delta^2/4+\delta^3/4$，再不用对数展开，直接由这个等式导出 $\epsilon=(3/8)\delta^2+O(\delta^3)$。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 将模型积分的上端点改为固定 $a\in(0,1]$，求 $\int_0^a [s(\delta+s)]^{-1/2}\,ds$ 的闭式与 $\delta\downarrow0$ 时的对数和常数项。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 求 $J(a)=\int_0^a [(1-2s/3)^{-1/2}-1]\,ds/s$ 的显式式子。若两支都只积分到 $s=a$，证明 $\Phi_a/2=\log(4a/\delta)+J(a)+o(1)$。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 令 $N(\epsilon)=\lfloor \Phi/(2\pi)\rfloor$。求其主增长项并说明余量有界，进而证明把很小的 $\epsilon$ 乘任意固定正数 $\lambda$ 时，未取整的圈数差趋于 $-\log\lambda/(2\pi)$。为什么对取整后的圈数不能一般保留同一个精确极限？

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 对恰好临界的入射支，使用[第十四章](14_schwarzschild_geodesic_potential_and_photon_sphere.md)的因式分解，求以方位角 $\varphi$ 为参数的 $r-3M$ 方程，证明 $(r-3M)e^{\varphi}$ 趋于某个严格正的有限常数。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
