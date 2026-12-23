# 第十九章　两条线很近却不在同一处，怎样测量它们的差

把一条线段往旁边挪一毫米，原线段与新线段分处两个位置；只按质量比较，它们的差仍可能有两条线段那么长。然而二者夹着的细带很薄，补上这片细带，就能把两条长边对消。平坦范数把「能用很薄的填充消掉多少」也纳入比较，因此能表达这种几何接近。本章先算一个两点的确切平坦距离，再用同伦估计证明平移与平滑在这种距离下的误差界。

## 19.1　剩下的部分直接数，可填的部分量填充

在 $\mathbb R^d$ 中，对紧支集正规 $k$-流定义
$$
\mathcal F(T)=\inf\{\mathbf M(R)+\mathbf M(S):T=R+\partial S\}, \tag{19.1}
$$
其中 $R$、$S$ 是紧支集正规流，次数分别是 $k,k+1$，系数取实数。若某个次数大于 $d$，该次数的流取零。这里采用整个欧氏空间上的范数，没有额外要求 $R,S$ 支持在预先指定的区域；也没有要求它们取整数重数。

取 $R=T,S=0$ 可知 $\mathcal F(T)\le \mathbf M(T)$。两份分解相加或乘标量，立即给三角不等式与齐次性。还需说明不会把一个非零流算成零。对任意光滑紧支集测试形式 $\omega$，
$$
|T(\omega)|=|R(\omega)+S(d\omega)|
\le\max(\|\omega\|_*,\|d\omega\|_*)\bigl(\mathbf M(R)+\mathbf M(S)\bigr).
$$
取下确界得到
$$
|T(\omega)|\le\max(\|\omega\|_*,\|d\omega\|_*)\mathcal F(T). \tag{19.2}
$$
于是 $\mathcal F(T)=0$ 将迫使 $T$ 在所有测试形式上为零，故它确实是范数。这个证明只用了测试形式给出的下界，没有声称一般的上确界与（19.1）必相等。

**例 19.1（两个点的距离）。** 设 $x\ne y$，则
$$
\mathcal F([x]-[y])=\min\{|x-y|,2\}. \tag{19.3}
$$
直接取残项得到上界 $2$；用从 $y$ 到 $x$ 的线段填充得到上界 $|x-y|$。为了得到相符的下界，记 $m=(x+y)/2$、$e=(x-y)/|x-y|$，在实轴上把 $\langle e,z-m\rangle$ 截断到 $[-1,1]$。得到的函数 $u(z)$ 的绝对值与 Lipschitz 常数都不超过 $1$，且 $u(x)-u(y)=\min\{|x-y|,2\}$。

这个 $u$ 尚非光滑紧支集。先卷积小尺度单位核，使函数一致接近 $u$，大小和 Lipschitz 常数依旧不超过 $1$；再乘一个在 $x,y$ 附近等于一、梯度至多 $C/R_0$ 的大半径紧支集截断。新函数的梯度至多 $1+C/R_0$，除以这个数便是（19.2）允许的测试零形式。让截断半径趋于无穷，再让卷积尺度趋零，给出所需的同一下界。这里的 $2$ 有明确意义：若两点相距太远，与其付足整条线段的填充成本，不如直接保留两份点质量。

## 19.2　同伦给平移的定量上界

**定理 19.2。** 设 $T$ 为紧支集正规 $k$-流，$\tau_a(x)=x+a$。则
$$
\mathcal F(\tau_{a\#}T-T)
\le |a|\bigl(\mathbf M(T)+\mathbf M(\partial T)\bigr). \tag{19.4}
$$

**证明。** 令 $H_t(x)=x+ta$，则 $\partial_tH=a$、$D_xH=\mathrm{id}$。由式（18.1）可用一个明确分解：
$$
\tau_{a\#}T-T=P_H(\partial T)+\partial P_H(T).
$$
用（18.2）分别估计扫描 $\partial T$ 与扫描 $T$ 的质量，即得（19.4）。若 $T$ 是环流，没有边界，则只付出中间扫过的填充物的成本。若有边界，边界沿平移路线上扫过的条带也必须用残项补回来；忽略它会使第一式的边界对不上。$\square$

例如一个有向圆周移到平行平面中的相邻圆周，两个圆的质量都不小，若支集不交，它们的差的质量也不会因距离很小而自动趋零。式（19.4）却保证，只要位移趋零，它们的平坦距离就趋零。

## 19.3　把许多小平移平均，既不增质量也不丢边界

**命题 19.3（紧支集卷积）。** 取非负光滑紧支集函数 $\rho_\varepsilon$，积分为 $1$，支集位于闭球 $\overline B(0,\varepsilon)$。定义
$$
T_\varepsilon(\omega)=\int_{\mathbb R^d}
\rho_\varepsilon(a)(\tau_{a\#}T)(\omega)\,da,\qquad
m_\varepsilon=\int_{\mathbb R^d}|a|\rho_\varepsilon(a)\,da.
$$
则 $T_\varepsilon$ 有光滑系数、紧支集，且
$$
\partial T_\varepsilon=(\partial T)_\varepsilon,\qquad
\mathbf M(T_\varepsilon)\le\mathbf M(T),\qquad
\mathcal F(T_\varepsilon-T)\le m_\varepsilon\bigl(\mathbf M(T)+\mathbf M(\partial T)\bigr). \tag{19.5}
$$

**证明。** 当 $a$ 在固定紧球中变化，平移后的测试形式的值与所有相关导数受同一紧集和统一界控制，因此对它们的流读数可积分，所得泛函仍是流。测试形式若在 $\operatorname{supp}T+\overline B(0,\varepsilon)$ 附近为零，积分便为零，故支集紧。边界公式由把 $d\omega$ 代入定义并用推前与边界交换得到。平移保持余质量，取平均不增质量，对边界也同样成立。

若用坐标 $k$-形式 $dx^I$，每个泛函 $f\mapsto T(f\,dx^I)$ 由质量界对 $f$ 的最大绝对值连续，所以由 Riesz 表示定理给一个有限带符号测度。$T_\varepsilon$ 的坐标测度是这些测度与 $\rho_\varepsilon$ 的卷积：这是将测试函数按 $x\mapsto x+a$ 平移再平均的直接换元。有限测度与光滑紧支核的卷积有光滑密度，故系数光滑。

最后不能仅从 $\mathcal F$ 的定义把积分挪过下确界。这里可对上节的**具体**分解取平均：把 $P_{H^a}(\partial T)$ 和 $P_{H^a}(T)$ 分别对 $a$ 用 $\rho_\varepsilon$ 加权，其中 $H^a_t(x)=x+ta$。两个平均仍是紧支正规流，质量由（18.2）分别给出 $m_\varepsilon\mathbf M(\partial T)$ 与 $m_\varepsilon\mathbf M(T)$ 的上界。边界可与平均交换，所以这两块为 $T_\varepsilon-T$ 给出合法分解，得（19.5）。$\square$

由于 $m_\varepsilon\le\varepsilon$，平滑流在平坦范数中趋向原流。但正规流的平滑近似一般改变重数与表示，本章没有由此推出整数流的逼近或紧性定理。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**19.1** 证明 $\mathcal F([x])=1$。再求 $c([x]-[y])$ 的平坦范数，其中 $c$ 为实数、$x\ne y$，并和它的质量比较。解释为何 $y\to x$ 时两种范数的结论可以不同。

</div>

<div data-mb-exercise="ch19-ex02">

**19.2** 由分解的定义证明边界对平坦范数是压缩的，即 $\mathcal F(\partial T)\le\mathcal F(T)$。再证明当流的次数等于环境维数时，平坦范数就是质量。

</div>

<div data-mb-exercise="ch19-ex03">

**19.3** 设光滑映射 $F$ 的全局 Lipschitz 常数为 $L>0$。证明
$$
\mathcal F(F_\#T)\le\max\{L^k,L^{k+1}\}\mathcal F(T).
$$
为什么需要一个覆盖所有可能填充位置的界，而不能只把 $L$ 换成 $DF$ 在 $\operatorname{supp}T$ 上的上界？

</div>

<div data-mb-exercise="ch19-ex04">

**19.4** 在一维环境 $\mathbb R$ 中，让 $T$ 成为从 $0$ 到 $\ell>0$ 的有向区间积分流，$a\in\mathbb R$。证明 $\mathcal F(\tau_{a\#}T-T)=2\min\{|a|,\ell\}$。若只把它当成平面里的一段，为什么不能照搬「平坦等于质量」这一步？

</div>

<div data-mb-exercise="ch19-ex05">

**19.5** 在 $\mathbb R^2$ 中令 $R_h$ 为矩形 $[0,1]\times[0,h]$ 的正向积分流，$h>0$，并取 $T_h=\partial R_h$。证明 $T_h$ 在平坦范数下趋向零，但其质量不趋向零。算出各自用到的确切边长或面积，说明这不违反（19.2）。

</div>
