# 第六十九章　环域的两种曲线族、Dirichlet 容量与共形畸变

上一章从曲线族加权长度和面积的比值定义极值长度，证明了它在共形变换下的不变性，并计算了矩形两个方向的精确值。对双连通的环域，可以选择两种更加具有拓扑意义的曲线族：一种连接内外边界，另一种闭合并围绕中心。它们的截然不同的方向仍产生互为倒数的极值长度，而且连接曲线的最小面积问题恰好有一个显式的调和势能答案。本章计算环域的这些量，随后讨论不再完全共形但局部畸变有定量界的变换，说明曲线族的模在怎样的意义下只能变化有限倍。

## 69.1 从内圆到外圆的连接曲线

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
将其积分并通过内部子曲线逼近端点，即得曲线加权长度至少为 $\log(R/r)$；径向线段达到。密度面积为
$$
 \int_A\frac1{|z|^2}\,dA=2\pi\int_r^R\frac{ds}{s}=2\pi\log(R/r).
$$
代入极值长度得下界。

为证上界，取任意合法密度 $\sigma$，对几乎每个角度 $\theta$，径向线段的加权长度为 $l(\theta)=\int_r^R\sigma(se^{i\theta})\,ds$。加权 Cauchy–Schwarz 给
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

因此以连接曲线极值长度定义的圆环共形模，只依赖半径比 $R/r$，不依赖绝对尺度。它正是将环域沿某条径向割开后使用复对数变换所得矩形的宽高比：径向对数宽度为 $\log(R/r)$，角度方向高度为 $2\pi$。这个几何解释与上面的直接积分证明一致。

## 69.2 绕中心的闭曲线

令 $\Gamma_{\rm l}$ 为环域中所有绕中心非零次数的闭合可求长曲线（曲线不要求简单）；绕数定义为沿闭曲线积分 $dz/(2\pi iz)$。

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
任意中间半径的圆周恰取得 $2\pi$。面积与上一节相同，因此有下界 $2\pi/\log(R/r)$。

反向对任意合法密度 $\sigma$，中间圆周的加权长度为 $l(s)=\int_0^{2\pi}\sigma(se^{i\theta})s\,d\theta$。由于每个圆周属于闭环曲线族，$l(s)\ge L_\sigma(\Gamma_{\rm l})$。对圆周角度用 Cauchy–Schwarz 得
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

两个极值长度恰成倒数。这里固定同一个密度却用于两种不同的拓扑曲线族，两个长度下界分别由对数半径变化和绕数给出。若两个圆环双全纯等价，则它们的连接曲线族或闭环曲线族在共形对应下保持（边界次序允许交换），因此半径比必相同。为避免依赖边界点逐个延拓，也可仅使用闭环族：域同胚诱导基本群同构，对环域的基本群 $\mathbb Z$，非零绕数恰表示非零同伦类，故闭环族不变。反过来若半径比相同，简单缩放就给出双全纯映射。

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
Cauchy–Schwarz 给 $\int_r^R|\partial_su|^2s\,ds\ge1/\log(R/r)$。空间梯度的平方不小于径向导数平方，再对角度积分即有同一能量下界。唯一性也可由等号条件验证：达到下界需要角向导数处处为零，且径向导数是常数倍的 $1/s$（Cauchy–Schwarz 等号），边值将系数确定为 $1/\log(R/r)$。故必须为 $u_*$。证毕。

还可以从极值长度二模的角度解释它：对任意边值候选 $u$，密度 $|\nabla u|$ 对连接内外边界的任意曲线均有长度至少一，由沿曲线的势差估计得到。因此它是二模的可行密度。极小的 $u_*$ 的梯度恰好达到该二模的最小面积值，故环域上的容量与二模完全相等。

## 69.4 允许有界的非共形畸变

设 $F:D\to D'$ 为实二维的 $C^1$ 微分同胚，逆映射也 $C^1$。在每个点令 $s_{\max}(z)\ge s_{\min}(z)>0$ 为其微分的两个奇异值。假设局部各向异性统一受控：
$$
 \frac{s_{\max}(z)}{s_{\min}(z)}\le K,\qquad K\ge1.
$$
允许两个奇异值自身随位置伸缩，只有它们的比值受约束。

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
因为 $s_{\max}^2\ge|\det DF|$，反向也有 $A(\rho)\ge A(\sigma)>0$，所以 $\rho$ 合法。上面的长度比较给
$$
 \lambda_D(\Gamma)\ge
 \frac{L_\sigma(F\Gamma)^2}{K A(\sigma)}.
$$
对目标密度取上确界，即 $\lambda_{D'}(F\Gamma)\le K\lambda_D(\Gamma)$。对逆映射，两个奇异值互为原奇异值倒数（交换顺序），比值上界仍为 $K$，应用同样估计得到另一方向。证毕。

例如矩形经过仿射伸缩 $(x,y)\mapsto(ax,by)$，$a,b>0$，其局部奇异值比是 $\max(a/b,b/a)$。对单位正方形的水平与垂直曲线族，变形后极值长度分别为 $a/b$ 与 $b/a$，正好有一个达到上界、另一个达到下界。所以只利用奇异值比时，常数 $K$ 一般不能改善。

此处证明限于 $C^1$ 微分同胚，使曲线链式法则与面积变量替换均成立；对更一般拟共形映射，需另行建立 Sobolev 正则性、典型曲线积分与模零例外族等内容，不能将这些证明环节简单省略。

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
