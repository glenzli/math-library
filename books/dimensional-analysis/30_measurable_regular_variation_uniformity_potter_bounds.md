# 第三十章　没有单调性时，固定倍率的正则变动仍能控制所有相近倍率吗

第二十一章用最终单调性把固定倍率的渐近比例变成一致尺度界，并据此计算积分。可是需要分析的响应可能有小幅不规则振荡，既不单调，也没有可靠的导数。逐一固定倍率的极限本身看起来没有理由控制随尺度变化的倍率。本章从可测性出发证明一般的局部一致收敛定理，再建立双向的 Potter 幂界与更一般的积分渐近，完整去掉先前的最终单调假设。

## 30.1　乘法尺度转为实直线的平移

设 $F:[x_0,\infty)\to(0,\infty)$ 是 Lebesgue 可测且处处有限正的函数，满足第二十一章的正则变动条件
$$
 \frac{F(\lambda x)}{F(x)}\longrightarrow \lambda^\alpha
 \quad (x\to\infty),\qquad \lambda>0,\quad\alpha\in\mathbb R.
 \tag{30.1}
$$
此处的极限针对所有足够大的实数 $x$，不是仅在几乎处处意义下成立。令 $L(x)=F(x)/x^\alpha$，并在足够大的对数尺度定义
$$
 g(t)=\log L(e^t).
$$
所有尺度变量都无量纲。由于对数和指数在紧区间局部双 Lipschitz，可测性保持。固定任意 $h\in\mathbb R$，(30.1) 等价于
$$
 g(t+h)-g(t)\longrightarrow0\qquad(t\to\infty).
 \tag{30.2}
$$
若 $h$ 固定，这个增量终将很小。我们要理解一个也随着 $t$ 移动、但限制在固定紧区间内的平移 $h=h(t)$。单调函数可以通过有限网格夹逼完成这一点；这里没有可用的夹逼顺序。

## 30.2　以两个大测度集合连接移动平移

**引理 30.1（趋零平移的统一连续性）。** 设 $g$ 是最终定义的有限实值 Lebesgue 可测函数，满足 (30.2)。若 $t_n\to\infty$、$\delta_n\to0$，则
$$
 g(t_n+\delta_n)-g(t_n)\longrightarrow0.
 \tag{30.3}
$$

**证明。** 固定 $\varepsilon>0$，考虑 $s\in[0,1]$ 上的两个可测集合
$$
 \begin{aligned}
 E_n&=\{s\in[0,1]:|g(t_n+s)-g(t_n)|<\varepsilon\},\\
 D_n&=\{s\in[0,1]:|g(t_n+\delta_n+s)
                     -g(t_n+\delta_n)|<\varepsilon\}.
 \end{aligned}
$$
对每个固定 $s$，两次平移的基点都趋于无穷大，所以 (30.2) 保证 $s$ 终将同时属于 $E_n,D_n$。在有限区间内对其补集指示函数用支配收敛，得到 $|E_n|\to1$、$|D_n|\to1$，其中 $|\cdot|$ 表示 Lebesgue 测度。

对充分大的 $n$，二者测度都大于 $3/4$ 且 $|\delta_n|<1/4$。区间 $[0,1]$ 与 $[\delta_n,1+\delta_n]$ 的并集长度 $1+|\delta_n|<5/4$。又平移保持测度，故
$$
 |E_n\cap(\delta_n+D_n)|
 \ge |E_n|+|D_n|-(1+|\delta_n|)>1/4.
$$
可取 $s_n\in E_n\cap(\delta_n+D_n)$，于是 $s_n-\delta_n\in D_n$。关键是两个良好增量的末端是同一个点：
$t_n+s_n=(t_n+\delta_n)+(s_n-\delta_n)$。由定义
$$
 |g(t_n+s_n)-g(t_n)|<\varepsilon,\qquad
 |g(t_n+s_n)-g(t_n+\delta_n)|<\varepsilon.
$$
三角不等式给 $|g(t_n+\delta_n)-g(t_n)|<2\varepsilon$，对任意给定 $\varepsilon$ 成立，故得 (30.3)。证毕。

这里没有假设 $g$ 逐点连续，更没有求导。尽管单个 $t_n$ 或 $t_n+\delta_n$ 本身可以是相当异常的点，两组平移增量的大测度良好集合仍迫使二者相近。

**定理 30.2（可测正则变动的局部一致收敛）。** 对 (30.1) 的可测正函数 $F$，当 $x\to\infty$ 时，
$$
 \sup_{\lambda\in[a,b]}
 \left|\frac{F(\lambda x)}{F(x)}-\lambda^\alpha\right|
 \longrightarrow0,\qquad 0<a<b<\infty.
 \tag{30.4}
$$

**证明。** 首先证明 (30.2) 对任意紧平移区间一致。否则存在 $\varepsilon>0$、$t_n\to\infty$、某固定有界闭区间中的 $h_n$，使 $|g(t_n+h_n)-g(t_n)|>\varepsilon$。由紧致性取子列使 $h_n\to h$。令 $u_n=t_n+h$、$\delta_n=h_n-h$，则引理30.1给 $g(t_n+h_n)-g(t_n+h)\to0$。而 (30.2) 对固定 $h$ 给 $g(t_n+h)-g(t_n)\to0$，相加矛盾。于是对 $h\in[\log a,\log b]$，上述对数增量一致趋零。指数化得到 $L(\lambda x)/L(x)\to1$ 在 $\lambda\in[a,b]$ 上一致。再乘紧区间上有界的 $\lambda^\alpha$，即得 (30.4)。证毕。

局部一致是对缩放倍率的统一结论，不是说 $F$ 在所有尺度上逼近同一个常数倍的幂函数。比如 $F(x)=x^\alpha\log x$ 仍没有有限的正归一常数。

## 30.3　从紧平移一致性到任意两个足够大的尺度

**定理 30.3（Potter 双向幂界）。** 在定理30.2的假设下，对任意 $\eta>0,C>1$，存在 $X>0$，使所有 $x,y\ge X$ 都满足
$$
 C^{-1}\min\{(y/x)^{\alpha-\eta},(y/x)^{\alpha+\eta}\}
 \le\frac{F(y)}{F(x)}
 \le C\max\{(y/x)^{\alpha-\eta},(y/x)^{\alpha+\eta}\}.
 \tag{30.5}
$$

**证明。** 取 $\tau=\min(\eta,\log C)>0$。由定理30.2的对数平移一致收敛形式，可选 $T$ 使所有 $t\ge T$ 及 $0\le h\le1$ 都有 $|g(t+h)-g(t)|\le\tau$。如果 $v\ge u\ge T$，将 $v-u=m+r$（整数 $m\ge0,0\le r<1$），把 $g(v)-g(u)$ 分成 $m$ 个单位步与一个不足单位的步。逐项相加得
$$
 |g(v)-g(u)|\le (m+1)\tau\le\eta(v-u)+\log C .
$$
若 $u\ge v\ge T$，交换两点同理。因此对任意 $x,y\ge X=e^T$，
$$
 |\log L(y)-\log L(x)|\le\eta|\log(y/x)|+\log C.
$$
取指数并乘 $(y/x)^\alpha$，注意 $y/x$ 大于或小于一时幂的次序不同，即得 (30.5)。证毕。

特别地，在 $y\ge x\ge X$ 时，$F(y)/F(x)$ 被 $C^{-1}(y/x)^{\alpha-\eta}$ 与 $C(y/x)^{\alpha+\eta}$ 夹住。对于 $L$，固定 $x=X$ 可得常数 $c_1,c_2>0$ 使 $c_1 y^{-\eta}\le L(y)\le c_2y^\eta$。因 $\eta$ 任意，取对数即得到 $\log L(y)/\log y\to0$。但反过来只有这个对数增长率，不能推出正则变动；第二十章的对数周期例子说明了差别。

## 30.4　非单调响应的积分也有精确比例常数

**定理 30.4（去掉单调性的 Karamata 积分公式）。** 除 (30.1) 外，假设 $F$ 局部可积。则当 $\alpha>-1$，
$$
 \int_{x_0}^x F(y)dy\sim\frac{xF(x)}{\alpha+1}.
 \tag{30.6}
$$
当 $\alpha<-1$，尾积分在充分大的 $x$ 处有限，且
$$
 \int_x^\infty F(y)dy\sim\frac{xF(x)}{-\alpha-1}.
 \tag{30.7}
$$

**证明。** 若 $\alpha>-1$，选 $\eta>0$ 使 $\alpha-\eta>-1$；固定 (30.5) 中的 $X\ge x_0$。对 $x\ge X$ 的下界 $F(x)\ge C^{-1}F(X)(x/X)^{\alpha-\eta}$ 给 $xF(x)\to\infty$，故初始有限段的贡献 $\int_{x_0}^X F(y)dy/[xF(x)]\to0$。在其余区间令 $y=xu$，得
$$
 \frac{\int_X^x F(y)dy}{xF(x)}
 =\int_0^1\mathbf1_{\{xu\ge X\}}\frac{F(xu)}{F(x)}\,du.
$$
对固定 $u>0$ 被积式趋于 $u^\alpha$，同时由 (30.5) 有 $C u^{\alpha-\eta}$ 的可积上界，所以支配收敛给积分极限 $1/(\alpha+1)$，即 (30.6)。

若 $\alpha<-1$，选 $\eta>0$ 使 $\alpha+\eta<-1$。对 $x\ge X$，在 $y=xu,u\ge1$ 的比值由 $C u^{\alpha+\eta}$ 控制，因此换元后的尾积分有限，且
$$
 \frac{\int_x^\infty F(y)dy}{xF(x)}
 =\int_1^\infty\frac{F(xu)}{F(x)}du
 \longrightarrow\int_1^\infty u^\alpha du
 =\frac1{-\alpha-1}.
$$
两种情形均无需最终单调性。证毕。

例如 $F(x)=x^\alpha(1+\frac14\sin(x^2)/x)$（$x>1$），因括号趋一而满足 (30.1)，但它的导数含有高频振荡。即使 $F$ 不单调，(30.6) 和 (30.7) 仍适用。临界指数 $\alpha=-1$ 不在证明覆盖范围内，仍需单独分析慢变因子，如第二十一章所示。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　获取对数平移。** 对 $F(x)=x^\alpha(2+\sin(\log\log x))$（$x>e$）证明 (30.1)，并写出 $g(t)$。此函数的慢变因子有正的有限极限吗？

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　移动倍率。** 假设 (30.1)，$\lambda(x)\to\lambda_0>0$。用定理30.2证明 $F(\lambda(x)x)/F(x)\to\lambda_0^\alpha$。为什么不能直接把变化的 $\lambda(x)$ 代进逐点极限的定义？

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　大尺度增长率。** 用 Potter 界严格证明对任意 $\alpha$ 有 $\log F(x)/\log x\to\alpha$，并讨论当 $\alpha>0$ 时 $F(x)$ 是否趋于无穷。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　非单调振荡的积分。** 取 $F(x)=x^{-3/2}(1+\frac12\sin(x^2)/x)$，$x\ge1$。求 $\int_x^\infty F(y)dy$ 的渐近主项，并直接估算振荡部分的积分误差。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　指数漂移的极限。** 对 $F(x)=x^\alpha\log x$，证明在 $\lambda$ 遍历整个 $[1,\infty)$ 时，即便归一化成 $F(\lambda x)/[\lambda^\alpha F(x)]$，也不存在收敛于一的统一误差界。说明这与定理30.2是否冲突。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
