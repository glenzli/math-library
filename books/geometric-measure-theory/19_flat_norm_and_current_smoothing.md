# 第十九章　两条线很近却不在同一处，怎样测量它们的差

把一条线段往旁边挪一毫米，原线段与新线段分处两个位置；只按质量比较，它们的差仍可能有两条线段那么长。然而二者夹着的细带很薄，补上这片细带，就能把两条长边对消。平坦范数把「能用很薄的填充消掉多少」也纳入比较，因此能表达这种几何接近。本章先算两个点的平坦距离，再用同伦估计控制平移和平滑的误差。最后借平滑的统一误差证明紧性，并在整数流中求出给定边界的最小质量填充。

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

由于 $m_\varepsilon\le\varepsilon$，平滑流在平坦范数中趋向原流。下一节用这项误差控制正规流的极限距离。极限能否继续取整数重数，还需要整流闭性。

## 19.4 同一个紧支集内的平坦紧性

称 $T_j$ **弱收敛**到 $T$，若对每一张固定的光滑紧支集测试形式 $\omega$，$T_j(\omega)\to T(\omega)$。由（19.2），实平坦范数收敛推出弱收敛。在固定支集和一致质量界下，边界的质量界使反向推论也成立。

**命题 19.4（正规流的紧性）。** 设 $T_j$ 是 $\mathbb R^d$ 中的一列正规 $k$-流，支集都包含在同一个紧集 $K$ 中，且设
$$
\sup_j\bigl(\mathbf M(T_j)+\mathbf M(\partial T_j)\bigr)\le C<\infty .
$$
则存在一个支集仍在 $K$ 内的正规流 $T$ 和一个弱收敛到 $T$ 的子列。对任一弱收敛到 $T$ 的子列，沿该子列还有 $\mathcal F(T_j-T)\to0$，并且
$$
\mathbf M(T)\le\liminf_j\mathbf M(T_j),\qquad
\mathbf M(\partial T)\le\liminf_j\mathbf M(\partial T_j).
\tag{19.6}
$$

**证明。** 与 §19.3 相同，将各坐标系数写成有限带符号测度 $\mu_j^I$，它们都支撑在 $K$ 内，总变差都不超过 $\mathbf M(T_j)$。$C(K)$ 在一致范数下有可数稠密集。对有限多个坐标测度和这份可数测试表作对角选取，得到沿同一子列在稠密集上的积分都有极限。统一的总变差界把收敛延伸到全部 $C(K)$，由 Riesz 表示得到极限测度 $\mu^I$。这些测度定义的流 $T$ 就是弱极限，支集仍在 $K$ 中。对任意固定测试形式，$\partial T_j(\eta)=T_j(d\eta)\to T(d\eta)=\partial T(\eta)$。用每个余质量至多一的测试形式取极限，再取上确界，即得（19.6）。所以 $T$ 正规，且 $\mathbf M(T)+\mathbf M(\partial T)\le C$。

现在沿任一弱收敛到 $T$ 的子列，先固定 $\varepsilon>0$。平滑后的第 $I$ 个系数在 $y$ 处读作
$$
(T_j)_\varepsilon^I(y)=T_j\bigl(\rho_\varepsilon(y-\,\cdot\,)\,dx^I\bigr).
$$
对每个固定 $y$，这是同一个光滑紧支集测试形式，故收敛到 $T_\varepsilon^I(y)$。这些光滑密度共同支撑在 $K+\overline B(0,\varepsilon)$，且由质量界，它们的一阶导数一致有界，界只随固定的核而变。在这个紧集上用有限网格逼近各点，逐点收敛和等度连续给出一致收敛。于是 $\mathbf M((T_j)_\varepsilon-T_\varepsilon)\to0$，因为这个质量至多是有限多个坐标密度差的 $L^1$ 范数之和。

最后由三角不等式、$\mathcal F\le\mathbf M$ 和（19.5），
$$
\mathcal F(T_j-T)\le
2C\varepsilon+\mathbf M((T_j)_\varepsilon-T_\varepsilon).
\tag{19.7}
$$
给定误差，先选足够小的 $\varepsilon$ 控制两端的平滑误差，再沿子列取足够大的 $j$ 控制中间项。这一步使用的是（19.1）允许实系数分解的平坦范数。

**推论 19.5（整数流的紧性）。** 若命题 19.4 中 $T_j$ 都是整数流，则其弱极限 $T$ 仍是整数流，因而同一子列在（19.1）的实平坦范数中收敛到一个整数流。

**证明。** 使用 Federer–Fleming 的**整流闭性定理**。对欧氏空间中整数流的一列弱收敛序列，若支集包含于同一个紧集，且质量与边界质量一致有界，则弱极限仍是整数流。这里给定统一质量界，可用在紧支集上一致逼近的光滑形式，把收敛从光滑测试延伸到连续紧支集测试。命题 19.4 验证了弱闭性所需的条件，并通过（19.7）在实平坦范数中给出收敛。[Federer–Fleming，《Normal and Integral Currents》，定理 8.12](https://doi.org/10.2307/1970227) [Lang，《Introduction to Geometric Measure Theory》，定理 3.6–3.7](https://people.math.ethz.ch/~lang/diab05_notes_rev.pdf#page=23)

## 19.5 给定有向边界的最小质量填充

**定理 19.6（整数流的 Euclidean Plateau 问题）。** 设 $1\le m\le d$，$B\in\mathbf I_{m-1}(\mathbb R^d)$。若 $m\ge2$，假设 $\partial B=0$。若 $m=1$，假设 $B(1)=0$。则有 $T\in\mathbf I_m(\mathbb R^d)$ 满足 $\partial T=B$，并在所有具有该边界的紧支集整数 $m$-流中达到最小质量。

**证明。** 取闭球 $K$，使 $B$ 的支集位于其内部。由[命题 18.4](18_normal_currents_boundary_and_cone.md)，整数锥是一个竞争者，故质量下确界有限。

为让逼近下确界的流支撑在同一紧集内，将每个竞争者推前到 $K$。最近点投影 $\pi:\mathbb R^d\to K$ 是 $1$-Lipschitz。事实上，球是凸的，最近点满足 $\langle x-\pi(x),z-\pi(x)\rangle\le0$ 对一切 $z\in K$ 成立，这可沿从 $\pi(x)$ 到 $z$ 的线段微分距离平方得到。分别把 $z$ 取为另一点的投影并相加，得到
$$
|\pi(x)-\pi(y)|^2\le\langle x-y,\pi(x)-\pi(y)\rangle
\le |x-y|\,|\pi(x)-\pi(y)|.
$$
由 §18.4 的推前定理，投影后的流仍是整数流，支集在 $K$ 内，质量不增，边界仍为 $B$，因为 $\pi$ 在 $B$ 的支集邻域内就是恒等映射。因此限制到 $K$ 所得的下确界与全空间相同。

可在 $K$ 中选一列竞争者 $T_j$，使其质量趋于该下确界。它们的边界都是 $B$，所以边界质量固定。由推论 19.5 取收敛子列，得到一个在 $K$ 内的整数流 $T$。边界的弱连续性给 $\partial T=B$，式（19.6）给 $\mathbf M(T)\le\liminf_j\mathbf M(T_j)$，故 $T$ 达到下确界。这个结论给出有向整数重数意义下的极小者。要识别某个具体填充是否极小，可用余质量为一的测试形式提供下界，详见[第三十章的校准](30_wirtinger_calibrations_and_complex_currents.md)。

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

<div data-mb-exercise="ch19-ex06">

**19.6** 在 $\mathbb R$ 上，将 $[0,1]$ 等分为 $j$ 段，令 $T_j$ 为每一段的左半段沿正向的积分流之和。计算 $\mathbf M(T_j)$ 和 $\mathbf M(\partial T_j)$，证明 $T_j$ 弱收敛到 $\tfrac12[0,1]$。说明这个极限为何不是整数流，并计算与极限的实平坦距离。

</div>

<div data-mb-exercise="ch19-ex07">

**19.7** 取实线上的整数零流 $T_j=[j]$，其中 $j$ 遍历正整数。求弱极限、质量及边界质量。用（19.3）证明没有实平坦收敛子列，指出命题 19.4 缺少哪项条件。

</div>

<div data-mb-exercise="ch19-ex08">

**19.8** 给定 $a\ne b$，在所有满足 $\partial T=[b]-[a]$ 的紧支整数一流中求最小质量。取沿 $b-a$ 的线性函数 $f$ 作边界测试，说明如何选截断使 $T(df)$ 合法，并保留质量下界。

</div>

<div data-mb-exercise="ch19-ex09">

**19.9** 在 $\mathbb R^3$ 的 $xy$ 平面上，令 $B$ 是半径 $R>0$ 的正向圆周流。在所有以 $B$ 为边界的紧支集整数二流中求最小质量。试用恰当形式 $dx\wedge dy=d(x\,dy)$，说明即使竞争者离开平面，下界仍成立。

</div>
