# 第一章　一条圆周映射何时能填进圆盘

把钟面上的指针转到三点钟，既可以从十二点钟顺着走四分之一圈，也可以反向走四分之三圈。两条路的起点和终点相同，却相差整整一圈。若始终用零到一之间的数记录方向，跨过十二点钟时读数会跳变。把读数放到整条实线上，就可以一路连续记录，并在回到同一个方向时数出转过了多少圈。

## 1.1 用实数提升整段路径

令 $S^1=\{z\in\mathbb C:|z|=1\}$，记 $q:\mathbb R\to S^1$ 为 $q(t)=e^{2\pi it}$。它的每个坐标值表示转过的圈数，相差整数的实数对应同一个点。若 $\alpha:[0,1]\to S^1$ 连续，称连续函数 $\widetilde\alpha:[0,1]\to\mathbb R$ 为它的**提升**，若 $q\circ\widetilde\alpha=\alpha$。

**命题 1.1（路径提升）。** 若 $q(a)=\alpha(0)$，则存在唯一的提升 $\widetilde\alpha$ 满足 $\widetilde\alpha(0)=a$。所有提升的端点增量 $\Delta(\alpha)=\widetilde\alpha(1)-\widetilde\alpha(0)$ 相同。

**证明。** 对任意 $u\in\mathbb R$，$q$ 将 $(u-1/2,u+1/2)$ 同胚到删去 $-q(u)$ 的圆。利用通常的极角坐标可取连续逆，逆在 $q(u)$ 处的值为 $u$。由 $\alpha$ 在紧区间上的一致连续性，取有限分点 $0=t_0<\cdots<t_m=1$，使每段上都有 $|\alpha(t)-\alpha(t_j)|<1$（$t_j\le t\le t_{j+1}$）。这一段的像避开 $-\alpha(t_j)$。

在第一段用以 $a$ 为中心的角度区间取逆。每一段完成后，以得到的末值作为下一段角度区间的中心。这样每段所得的提升在共同端点取相同值，粘成整个区间上的连续提升。若两提升有相同像，它们的差逐点为整数。连续整数值函数在连通区间上恒定，因此同起值的提升必相同，取不同起值则只相差一个常整数。端点增量由此与选择无关。

若 $\alpha,\beta$ 首尾可接，设 $\alpha*\beta$ 表示先走 $\alpha$ 再走 $\beta$。将 $\alpha$ 的提升末值作为 $\beta$ 的起值，得到

$$
\Delta(\alpha*\beta)=\Delta(\alpha)+\Delta(\beta).
$$

反向路 $\alpha^{\mathrm{rev}}(t)=\alpha(1-t)$ 使用反向提升，故 $\Delta(\alpha^{\mathrm{rev}})=-\Delta(\alpha)$。这两个等式也适用于把一条路按任意有限分段拆开后重新线性参数化。逐点乘积 $\alpha\beta$ 可用两个实数提升之和来提升，所以 $\Delta(\alpha\beta)=\Delta(\alpha)+\Delta(\beta)$。接续动作与同时转动都可以用增量加法计算。

## 1.2 闭路的绕数只记录整数差

若 $\alpha(0)=\alpha(1)$，则 $\Delta(\alpha)$ 为整数，称为**绕数**。对连续映射 $g:S^1\to S^1$，以 $\alpha(t)=g(q(t))$ 沿标准逆时针方向走一圈，记其绕数为 $\operatorname{wind}(g)$。例如 $g(z)=z^m$ 的提升可取 $mt$，所以 $\operatorname{wind}(g)=m$，其中 $m$ 可以为负。

**命题 1.2（同伦和乘法）。** 设 $g,h:S^1\to S^1$ 连续，则

$$
\operatorname{wind}(gh)=\operatorname{wind}(g)+\operatorname{wind}(h),
\qquad
\operatorname{wind}(\overline g)=-\operatorname{wind}(g),
$$

其中 $\overline g$ 表示逐点复共轭。若 $g,h$ 通过圆周值的连续同伦相连，则两者绕数相等。

**证明。** 乘法来自提升之和。共轭对应提升取负，故绕数变号。

先设 $|g(z)-h(z)|<2$ 对每个 $z\in S^1$ 成立。比值 $h(z)\overline{g(z)}$ 避开 $-1$，所以可用 $q$ 在 $(-1/2,1/2)$ 上的逆给它一份单值连续的实数角度。沿 $z=q(t)$ 回到原点时角度也回到原值，故该比值绕数为零。由乘法公式得 $\operatorname{wind}(h)=\operatorname{wind}(g)$。

一般设同伦为 $H:S^1\times[0,1]\to S^1$。由紧性和一致连续性，可选有限个参数分点，使相邻两时刻的映射对所有 $z$ 的距离都小于 $2$。逐步应用上段结论，首尾的绕数相等。这个论证也允许同伦的起始圆周点在过程中移动。

可以用绕数比较看起来相似的映射。对 $0\le r<1$，映射 $(z-r)/|z-r|$ 可在分母不为零时通过令 $r$ 连续降到零，得到与 $z\mapsto z$ 的同伦，故绕数为 $1$。对 $r>1$，映射 $(z-r)/|z-r|$ 可把 $z$ 的系数从 $1$ 降为 $0$，得到恒为 $-1$ 的映射，故绕数为零。跨越 $r=1$ 时，分子会在边界点 $z=1$ 变成零，原来的圆周值公式在这里失去了定义。

## 1.3 圆盘需要一份能闭合的实数角度

记 $D^2=\{z\in\mathbb C:|z|\le1\}$，边界取 $S^1$。

**定理 1.3（填盘判据）。** 对连续 $g:S^1\to S^1$，以下三项等价。

1. 存在连续 $G:D^2\to S^1$，使 $G|_{S^1}=g$。
2. $\operatorname{wind}(g)=0$。
3. 存在连续 $\varphi:S^1\to\mathbb R$，使 $g=q\circ\varphi$。

**证明。** 若有 $G$，则 $H(z,r)=G(rz)$ 给出从常值映射 $G(0)$ 到 $g$ 的同伦。由命题 1.2，$g$ 的绕数等于常值映射的绕数，即零。

若绕数为零，把 $g\circ q$ 限制到 $[0,1]$，按命题 1.1 提升。绕数为零说明提升的两个端点值相同。区间把两个端点识别后得到圆周，故提升下降为连续 $\varphi:S^1\to\mathbb R$，且 $q\circ\varphi=g$。

若有 $\varphi$，设 $G(rz)=q(r\varphi(z))$，其中 $0<r\le1$、$z\in S^1$，并取 $G(0)=1$。边界上 $r=1$ 给出 $g$。由于 $\varphi$ 在圆周上有界，$r\varphi(z)$ 当 $r\to0$ 时一致趋于零，故 $G$ 在原点连续。其余点的连续性由极坐标表示直接得到。

例如，$z\mapsto z$ 无法连续延拓为只取单位复数值的圆盘映射。允许取值落在整个闭圆盘时，$G(z)=z$ 就给出了延拓，因此这个阻碍取决于目标空间。给定任意两个绕数相同的圆周值映射，它们的逐点比值有一个全局实数角度，把这个角度乘以同伦时间，即可逐步把一个变为另一个。

上述证明使用圆周指数映射和紧区间分段，给出了覆盖提升在本例中的直接构造。可参照 Allen Hatcher，*Algebraic Topology*（Cambridge University Press，2002），§1.3 命题 1.30 的一般覆盖提升，以及 §1.1 的圆周基本群计算。[作者发布的教材](https://pi.math.cornell.edu/~hatcher/AT/AT..pdf)

在一个由多个圆盘粘成的空间中，可以沿每个面的边界做同样的测试。共同边上的角度如果发生改动，各个相邻面的绕数会按经过那条边的方向同时变化。[第二章](02_relative_cellular_obstruction.md)就用这个共同变化来计算是否能填完所有面。

## 习题

<div data-mb-exercise="co01-periodic-correction">

**练习 1.1。** 设 $\alpha(t)=q(a+mt+b\sin(2\pi t))$，其中 $a,b\in\mathbb R$、$m\in\mathbb Z$。求它的绕数，给出把它同伦到 $t\mapsto q(a+mt)$ 的同伦，并判断何时能填盘。

</div>

<div data-mb-exercise="co01-path-increment">

**练习 1.2。** 比较从 $1$ 到 $i$ 的两条路 $\alpha(t)=q(t/4)$ 与 $\beta(t)=q(-3t/4)$ 的端点增量。求按顺序接成的闭路 $\alpha*\beta^{\mathrm{rev}}$ 的绕数。

</div>

<div data-mb-exercise="co01-product-winding">

**练习 1.3。** 对 $z\in S^1$，令

$$
g(z)=\left(\frac{z-\tfrac12}{|z-\tfrac12|}\right)^3
\,\left(\frac{z-2}{|z-2|}\right)^2 .
$$

求 $g$ 的绕数，并判断它是否能填盘。

</div>

<div data-mb-exercise="co01-annulus">

**练习 1.4。** 设 $g_1,g_2:S^1\to S^1$。证明存在定义在 $1\le|z|\le2$ 上的连续圆周值映射，其内、外圆限制分别为 $g_1(z)$ 与 $g_2(z/2)$，当且仅当按相同逆时针参数计算的两绕数相等。给出绕数相等时的构造。

</div>

<div data-mb-exercise="co01-relative-basepoint">

**练习 1.5。** 若 $g(1)=h(1)=1$，证明存在始终把 $1$ 映到 $1$ 的同伦连接 $g,h$，当且仅当它们的绕数相等。显式说明怎样为逐点比值挑取在 $1$ 处为零的实数角度。

</div>
