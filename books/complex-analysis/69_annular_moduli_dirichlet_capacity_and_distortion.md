# 第六十九章　环域的共形模、Dirichlet 容量与有界畸变

环域包含两种基本曲线族：连接内外边界的曲线族，以及具有非零绕数的闭曲线族。本章计算两种曲线族的极值长度，证明它们互为倒数，并将连接曲线族的二模与 Dirichlet 容量的极小值联系起来。进一步研究局部奇异值之比一致有界的微分同胚，建立极值长度在此类变换下的双边畸变估计。

## 69.1 内外边界连接曲线的极值长度

固定 $0<r<R<\infty$，令 $A=\{z:r<|z|<R\}$。设 $\Gamma_{\rm c}$ 为内圆到外圆的局部可求长曲线族，曲线端点取边界极限。

**定理 69.1（连接曲线的环域模）。**
$$
 \lambda_A(\Gamma_{\rm c})=\frac1{2\pi}\log\frac Rr .
 \tag{69.1}
$$

**证明。** 取密度 $\rho(z)=1/|z|$。对连接两圆的任意曲线，局部按弧长参数 $z(t)$ 表示，由链式法则
$$
 \left|\frac d{dt}\log|z(t)|\right|\le\frac{|z'(t)|}{|z(t)|}.
$$
对内部子曲线积分，再取趋向两端点的极限，即得加权长度不小于 $\log(R/r)$，径向线段达到该下界。密度的面积为
$$
 \int_A\frac1{|z|^2}\,dA=2\pi\int_r^R\frac{ds}{s}=2\pi\log(R/r).
$$
代入极值长度得下界。

为证上界，取任意合法密度 $\sigma$。对几乎每个角度 $\theta$，径向线段的加权长度为 $l(\theta)=\int_r^R\sigma(se^{i\theta})\,ds$。由加权 Cauchy–Schwarz 不等式得
$$
 l(\theta)^2\le
 \left(\int_r^R\sigma(se^{i\theta})^2s\,ds\right)
 \left(\int_r^R\frac{ds}s\right).
$$
这些线段属于连接曲线族，所以其长度不小于 $L_\sigma(\Gamma_{\rm c})$。对 $\theta$ 积分得到
$$
 2\pi L_\sigma(\Gamma_{\rm c})^2\le A(\sigma)\log(R/r).
$$
取上确界即得相反不等式。证毕。

因此，以连接曲线的极值长度定义圆环的共形模，该模仅依赖半径比 $R/r$，与绝对尺度无关。从几何上看，沿径向切开环域并取复对数，得到矩形的径向对数宽度为 $\log(R/r)$，角方向高度为 $2\pi$，其宽高比正与上述计算一致。

## 69.2 非零绕数闭曲线的极值长度

令 $\Gamma_{\rm l}$ 为环域内所有具有非零绕数的闭合可求长曲线构成的曲线族，不要求曲线简单。绕数由沿闭曲线的积分 $dz/(2\pi iz)$ 定义。

**定理 69.2（闭环曲线的极值长度）。**
$$
 \lambda_A(\Gamma_{\rm l})=\frac{2\pi}{\log(R/r)} .
 \tag{69.2}
$$

**证明。** 同样取 $\rho(z)=1/|z|$。若曲线的绕数为非零整数 $k$，
$$
 \ell_\rho(\gamma)=\int_\gamma\frac{|dz|}{|z|}
 \ge\left|\int_\gamma\frac{dz}{z}\right|
 =2\pi |k|\ge2\pi.
$$
任何位于环域内的同心圆周，其加权长度恰为 $2\pi$。密度面积与上一节相同，故极值长度不小于 $2\pi/\log(R/r)$。

反之，取任意合法密度 $\sigma$，半径为中间值的圆周的加权长度为 $l(s)=\int_0^{2\pi}\sigma(se^{i\theta})s\,d\theta$。由于每个圆周均属于闭曲线族，故 $l(s)\ge L_\sigma(\Gamma_{\rm l})$。对角度变量应用 Cauchy–Schwarz 不等式得
$$
 l(s)^2\le2\pi s\int_0^{2\pi}\sigma(se^{i\theta})^2s\,d\theta.
$$
从而
$$
 A(\sigma)\ge
 \int_r^R\frac{L_\sigma(\Gamma_{\rm l})^2}{2\pi s}\,ds
 =\frac{L_\sigma(\Gamma_{\rm l})^2}{2\pi}\log(R/r).
$$
取比值上确界完成证明。证毕。

两个极值长度互为倒数；同一密度对两个曲线族的长度下界分别来自对数半径变化量与绕数。若两个圆环双全纯等价，可只考察闭曲线族而不要求边界延拓：该域同胚诱导基本群同构，环域的基本群为 $\mathbb Z$，非零绕数恰表示非零同伦类。故闭合非零绕数曲线族在映射及逆映射下相互对应（可求长性由紧曲线上的光滑性保持）。由定理 68.2 和 69.2，两圆环的半径比必相同。反之，半径比相同的两圆环可由正实数缩放双全纯对应。

## 69.3 Dirichlet 容量与调和函数

在环域 $A$ 上设
$$
 \mathcal C(A)=\inf\left\{\int_A|\nabla u|^2\,dA:
 u\in C^1(\overline A;\mathbb R),\ u|_{|z|=r}=0,\ u|_{|z|=R}=1\right\}.
$$
这是此处的二次 Dirichlet 容量，和上一册逼近论中的对数容量并非同一概念。

**定理 69.3（环域容量的精确值）。**
$$
 \mathcal C(A)=\frac{2\pi}{\log(R/r)}
 =\frac1{\lambda_A(\Gamma_{\rm c})},
$$
唯一能量极小者为
$$
 u_*(z)=\frac{\log(|z|/r)}{\log(R/r)}.
$$

**证明。** $u_*$ 在闭环域上光滑且满足两个常数边值，梯度模为 $1/(|z|\log(R/r))$，故直接积分给能量 $2\pi/\log(R/r)$。反向对任意候选 $u$ 和固定角度 $\theta$，
$$
 1=u(Re^{i\theta})-u(re^{i\theta})
 =\int_r^R\partial_su(se^{i\theta})\,ds.
$$
Cauchy–Schwarz 给 $\int_r^R|\partial_su|^2s\,ds\ge1/\log(R/r)$。空间梯度的平方不小于径向导数平方，再对角度积分即有同一能量下界。唯一性也可由等号条件验证：若能量达到下界，角向导数平方的积分必须为零，且几乎每个角度上的径向 Cauchy–Schwarz 不等式取等。由于 $u$ 为 $C^1$，角向导数连续，故其处处为零，$u$ 只依赖半径；径向导数满足 $u'(s)=c/s$ 几乎处处，也由连续性推广到所有 $s$，边值将系数确定为 $c=1/\log(R/r)$。故必须为 $u_*$。证毕。

该容量也可由曲线族的二模解释：任一满足常数边值的候选函数 $u$ 的梯度模 $|\nabla u|$ 给出可行密度，因为沿每条内外边界连接曲线的积分不小于两端的势差一。极小函数 $u_*$ 的梯度模达到二模的最小面积。因此环域的 Dirichlet 容量与连接曲线族的二模相等。

## 69.4 有界畸变下的极值长度比较

设 $F:D\to D'$ 为实二维的 $C^1$ 微分同胚，逆映射也 $C^1$。在每个点令 $s_{\max}(z)\ge s_{\min}(z)>0$ 为其微分的两个奇异值。假设局部各向异性统一受控：
$$
 \frac{s_{\max}(z)}{s_{\min}(z)}\le K,\qquad K\ge1.
$$
该条件只限制两个奇异值之比，允许它们随位置发生不同程度的缩放。

**定理 69.4（极值长度的有界畸变比较）。** 对域内任意局部可求长曲线族 $\Gamma$，令 $F\Gamma$ 为其像族，则
$$
 \frac1K\lambda_D(\Gamma)\le
 \lambda_{D'}(F\Gamma)\le K\lambda_D(\Gamma).
 \tag{69.3}
$$

**证明。** 对目标域合法密度 $\sigma$，定义 $\rho(z)=\sigma(F(z))s_{\max}(z)$。微分的算子范数正是 $s_{\max}$，故沿每条曲线链式法则给 $\ell_\sigma(F\gamma)\le\ell_\rho(\gamma)$。同时绝对 Jacobian 为 $s_{\max}s_{\min}$，故
$$
 \begin{aligned}
 A(\rho)
 &=\int_D\sigma(F(z))^2s_{\max}(z)^2\,dA(z)\\
 &\le K\int_D\sigma(F(z))^2|\det DF(z)|\,dA(z)
 =K A(\sigma).
 \end{aligned}
$$
又由 $s_{\max}^2\ge|\det DF|$ 得 $A(\rho)\ge A(\sigma)>0$，故 $\rho$ 为合法密度。以上长度比较蕴含
$$
 \lambda_D(\Gamma)\ge
 \frac{L_\sigma(F\Gamma)^2}{K A(\sigma)}.
$$
对目标域的合法密度取上确界，即得 $\lambda_{D'}(F\Gamma)\le K\lambda_D(\Gamma)$。对于逆映射，其两个奇异值为原奇异值倒数，大小顺序互换，故奇异值比仍不超过 $K$。将已证不等式应用于逆映射，得到所需另一方向。

例如矩形经过仿射伸缩 $(x,y)\mapsto(ax,by)$，$a,b>0$，其局部奇异值比是 $\max(a/b,b/a)$。对单位正方形的水平与垂直曲线族，变形后极值长度分别为 $a/b$ 与 $b/a$，正好有一个达到上界、另一个达到下界。所以只利用奇异值比时，常数 $K$ 一般不能改善。

本文的证明适用于 $C^1$ 微分同胚，以保证沿曲线的链式法则及面积换元成立。推广至一般拟共形映射还须建立相应的 Sobolev 正则性、曲线积分性质以及零模例外曲线族的理论。

## 习题

<div data-mb-exercise="ch69-ex01">

**69.1** 在圆环 $1<|z|<e^3$ 中，求连接曲线与闭环曲线的极值长度以及二次 Dirichlet 容量。

</div>

<div data-mb-exercise="ch69-ex02">

**69.2** 对 $2<|z|<8$，写出容量达到极小的调和势 $u_*$，求在 $|z|=4$ 的值并计算梯度模。

</div>

<div data-mb-exercise="ch69-ex03">

**69.3** 在环域 $r<|z|<R$ 中取密度 $\rho(z)=c/|z|$，$c>0$。若希望所有连接曲线长度至少为一，求最小可行 $c$ 及对应面积。

</div>

<div data-mb-exercise="ch69-ex04">

**69.4** 对环域划定的连接族，若通过 $C^1$ 微分同胚变到另一个区域中的连接族，且奇异值比至多为二，已知原极值长度为三，求像族极值长度的上下界。

</div>

<div data-mb-exercise="ch69-ex05">

**69.5** 对圆环 $1<|z|<R$，作径向幂变换 $F(re^{i\theta})=r^\alpha e^{i\theta}$，其中 $\alpha>0$。计算局部奇异值比以及连接极值长度的变化因子，核对定理 69.4 的锐性。

</div>

[本章习题解答](SOLUTIONS.md#第六十九章)
