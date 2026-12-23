# 第十九章　测地路线都是直线，体积沿它走也一定不变吗

两把尺在同一张图上都把直线当作最短路线，走同一路段所需的参数和对应的体积却可以不同。单位球里的 Funk 尺和 Klein 尺正好给出对照。它们的路线相同，我们只需追踪速度沿直线重标定的比率，就能算出沿途的畸变。然后给欧氏长度加一个只依赖端点的项，看它何时仍能找到一份处处消去体积变化的密度。

## 19.1 直线路线把喷流迹变成一个标量

在局部射影平坦坐标中，未参数化测地线为直线。第十一章说明喷流系数可写为 $G^i(x,v)=P(x,v)v^i$，其中 $P$ 正一次齐次，而且
$$
P(x,v)=\frac{D_xF(x,v)[v]}{2F(x,v)} .
$$
确切地说，直线路线使加速度与速度平行；能量参数使 $F$ 不变，而此时 $\dot v=-2Pv$，所以链式法则给 $D_xF[v]=2P D_vF[v]=2PF$。

**命题 19.1（射影喷流的 $S$-曲率）。** 在这张坐标图内，相对光滑正密度 $\sigma(x)|dx^1\cdots dx^n|$，
$$
S_\mu(x,v)=(n+1)P(x,v)-D_x\log\sigma(x)[v].
$$

**证明。** $\sum_i\partial_{v^i}(Pv^i)=nP+D_vP[v]=(n+1)P$，末式用 $P$ 的正一次齐次性。代入命题 18.2 即得。特别地，在该图内若能找到使 $S$ 恒为零的密度，$P(x,\cdot)$ 必为线性函数，且其系数一形式必须等于 $(n+1)^{-1}d\log\sigma$。这个讨论把密度保持在同一张坐标图里，不能忽略改变坐标时的 Jacobian。

## 19.2 同一单位球上的两种自然密度

令 $B=\{x\in\mathbb R^n:|x|<1\}$，记 $\Delta(x)=1-|x|^2$，并用第九章的记号写 Funk 尺
$$
F_{\mathrm F}=\alpha+\beta,\qquad
\alpha(x,v)=\frac{\sqrt{\Delta(x)|v|^2+\langle x,v\rangle^2}}{\Delta(x)},\qquad
\beta(x,v)=\frac{\langle x,v\rangle}{\Delta(x)}.
$$
这里 $\alpha$ 是 Klein 球的黎曼范数。若正向射线 $x+sv$ 在 $s=s_*>0$ 首次碰到边界，则 $F_{\mathrm F}(x,v)=1/s_*$。把起点轻移到 $x+t v$，边界参数只少了 $t$，所以
$$
F_{\mathrm F}(x+t v,v)=\frac{F_{\mathrm F}(x,v)}{1-t F_{\mathrm F}(x,v)}
\quad\text{对足够小的 } |t| .
$$
因此 $D_xF_{\mathrm F}[v]= F_{\mathrm F}^2$。第八、十一章建立了其直线路线，故射影因子是 $P_{\rm F}=F_{\mathrm F}/2$。

**命题 19.2（Funk 的两份自然 $S$-曲率）。** 对 Busemann–Hausdorff 密度与 Holmes–Thompson 密度，分别有
$$
S_{\mathrm{BH},\mathrm F}(x,v)=\frac{n+1}{2}(\alpha(x,v)+\beta(x,v)),\qquad
S_{\mathrm{HT},\mathrm F}(x,v)=\frac{n+1}{2}(\alpha(x,v)-\beta(x,v)).
$$
没有光滑正密度能在任一底点同时将所有方向的 $S$ 消去。

**证明。** Funk 切单位球的条件 $F_{\mathrm F}(x,v)\le1$ 等价于 $x+v\in\overline B$：射线到边界的参数至少为一；零向量也满足两式。因此切球是 $\overline B-x$，欧氏体积不变，BH 密度系数为一。命题 19.1 直接给第一式。

由第七章的余切球平移公式，Funk 的 HT 密度等于 $\alpha$ 的黎曼密度。$\alpha^2$ 的矩阵在径向上的特征值为 $\Delta^{-2}$，在垂直方向为 $\Delta^{-1}$；在 $x=0$ 整个矩阵都是恒等。故 HT 密度系数为 $\Delta^{-(n+1)/2}$，从而
$$
D_x\log\sigma_{\mathrm{HT}}[v]=(n+1)\frac{\langle x,v\rangle}{\Delta(x)}=(n+1)\beta(x,v).
$$
代入命题 19.1 得第二式。两种自然密度给出的 $S$ 都在非零方向上严格为正，因为 $\alpha>|\beta|$。对任意密度，偶部与 BH 密度的相同，恒等于 $(n+1)\alpha/2>0$，因此不可能同时把 $v$ 和 $-v$ 的值都消去。

反过来看 Klein 尺 $\alpha$ 本身。两种自然密度现在都等于黎曼体积，畸变为零，故 $S_{\mathrm{BH},\alpha}=S_{\mathrm{HT},\alpha}=0$。这不与第九章的负一曲率矛盾：$S$ 量的是方向畸变沿测地流的变化，旗曲率量的是附近测地线怎样相互偏离。

## 19.3 加上一个端点项，也会留下无法消去的变化

令 $U\subset\mathbb R^n$ 是连通开集，取光滑函数 $\psi$，使 $|\nabla\psi|<1$，并令
$$
F_\psi(x,v)=|v|+D\psi(x)[v].
$$
两条具有同端点的曲线，各自的 $F_\psi$ 长度都等于原欧氏长度加上同一个端点差。局部任意足够短的一段直线仍是最短路线，故测地线按能量参数重标后未参数化路线是直线。第七章的余切平移还说明，$F_\psi$ 的 HT 密度就是原欧氏密度。于是有
$$
P_\psi(x,v)=\frac{D^2\psi(x)[v,v]}{2F_\psi(x,v)},\qquad
S_{\mathrm{HT},\psi}(x,v)=\frac{(n+1)D^2\psi(x)[v,v]}{2(|v|+D\psi(x)[v])}.
$$

**定理 19.3（何时能换密度抹平端点项的影响）。** 上述 $F_\psi$ 存在使 $S_\mu$ 在所有非零速度上恒为零的正密度，当且仅当 $\psi$ 是仿射函数。

**证明。** 如果这样的密度存在，第十八章的换密度公式说明，$S_{\mathrm{HT},\psi}$ 的偶部必须为零。记 $a=|v|$、$b=D\psi(x)[v]$，那么 $|b|<a$，而 Hessian 二次型在 $v$ 与 $-v$ 处相同。计算偶部得到
$$
\frac{S_{\mathrm{HT},\psi}(x,v)+S_{\mathrm{HT},\psi}(x,-v)}{2}
=\frac{(n+1)a\,D^2\psi(x)[v,v]}{2(a^2-b^2)}.
$$
因系数始终正，二次型必须在所有非零向量上为零。由极化，$D^2\psi=0$，故 $\nabla\psi$ 局部常数，在连通开集上就是某个常向量，$\psi$ 为仿射函数。反之若 $\psi$ 仿射，则 $F_\psi$ 不依赖底点，$S_{\mathrm{HT},\psi}=0$，欧氏密度即可。

因此，“添的是恰当一形式”保证的是有向最短路线未变，并不保证与测地喷流有关的方向体积变化可消去。此结论只针对这里的欧氏基尺和恰当 Randers 扰动，不是所有 Finsler 度量的零 $S$-曲率分类。Funk 的射影因子及其正反向模型，也可对读 [Shen，Funk Metrics and R-Flat Sprays](https://arxiv.org/abs/math/0109037)。

## 19.4 习题

<div data-mb-exercise="ch19-ex01">

令 $x=r e_1$，$0<r<1$，在单位球的 Funk 模型中分别取 $v=e_1$ 和 $v=-e_1$。用到边界的时间直接算 $F_{\rm F}$ 的两个值，再列出 BH 和 HT 两种密度下对应的四个 $S$-曲率值。

</div>

<div data-mb-exercise="ch19-ex02">

设 $F_0$ 在一张坐标图内射影平坦，射影因子为 $P_0$。若 $\widetilde F=F_0+d\psi$ 仍是强凸 Finsler 度量，证明
$$
\widetilde P
=\frac{F_0P_0+\tfrac12D^2\psi(x)[v,v]}{\widetilde F}.
$$
再求它和 $F_0$ 各自相对 HT 密度的 $S$-曲率之差。

</div>

<div data-mb-exercise="ch19-ex03">

在 $|c||x|<1$ 的欧氏开球上取 $c\ne0$，$\psi(x)=c|x|^2/2$。计算原点处所有方向上的 $S_{\mathrm{HT},\psi}(0,v)$，并说明即便只要求在原点，为什么不存在密度能同时将两个相反方向的 $S$ 消掉。

</div>

<div data-mb-exercise="ch19-ex04">

考虑去掉球心的 Funk 单位球。找出所有径向正密度 $\sigma(r)|dx^1\cdots dx^n|$，使每个点的外向径向欧氏单位速度 $v=x/|x|$ 都有 $S_\mu(x,v)=0$。算出同一点的反向径向速度下的 $S_\mu$。

</div>

<div data-mb-exercise="ch19-ex05">

在平坦环面上取光滑实函数 $\psi$，且 $|d\psi|<1$。仍令 $F_\psi=|v|+d\psi_x(v)$。若存在某一正密度使 $S_\mu(x,v)\ge0$ 对所有点、所有非零方向成立，证明 $\psi$ 必为常数。可将 $\psi$ 提升为欧氏空间中的周期函数。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
