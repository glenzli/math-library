# 第一百五十七章 障碍方程、法映射与同一个 Newton 方向

有的坐标在极限中必须贴着边界，正乘积路径便让它比其它坐标小得多。在原变量的障碍方程里，这会产生一个巨大的对角项。该项不表示问题失去了唯一性：恰好相反，它把一个接近边界的坐标约束得很强。困难在于同一个线性系统里同时出现很大和普通的尺度。用法映射坐标重排这个系统，可以把强约束的尺度交给变量变换，还能在近似求解后用原变量线性方程的残差验收。

## 157.1 原变量的障碍残差怎样认证到原解的距离

在 $C=[0,\infty)^n$（$n\ge1$）上考虑 $\langle F(x)-\beta,u-x\rangle\ge0$ 对所有 $u\in C$，其中 $F:\mathbb R^n\to\mathbb R^n$ 全局 $m$-强单调、$L$-Lipschitz、$m>0$，$\beta\in\mathbb R^n$。令 $x_*$ 为原解、$y_*=F(x_*)-\beta$；两者非负且坐标乘积为0。给定 $\tau>0$，对 $x>0$（逐坐标严格正）定义障碍残差

$$
H_\tau(x)=F(x)-\beta-\left(\frac{\tau^2}{x_j}\right)_{j=1}^n.
$$

各除法只在严格正域定义。若 $H_\tau(x)=0$，则 $y=F(x)-\beta$ 严格正且 $x_j y_j=\tau^2$，反之亦然。由[第153章](153_smooth_orthant_complementarity_central_path.md)，它有唯一零点 $x_\tau$。即使 $F$ 不是梯度，$x_j\mapsto-\tau^2/x_j$ 也是递增函数；所以 $H_\tau$ 在正域仍 $m$-强单调。把此不等式用在 $x,x_\tau$，得到 $\|x-x_\tau\|\le\|H_\tau(x)\|/m$。

若只想认证与**原解**的距离，可以直接合并障碍偏差与当前残差。对任一 $x>0$ 令 $y=(\tau^2/x_j)_j$，则 $F(x)-\beta=y+H_\tau(x)$。写 $e=x-x_*$、$R=\|H_\tau(x)\|$。由强单调性、非负性及零乘积，

$$
m\|e\|^2\le e^T(y-y_*)+e^TH_\tau(x)\le n\tau^2+R\|e\|.
$$

第二步展开第一项为 $n\tau^2-x^Ty_*-x_*^Ty$，并应用 Cauchy–Schwarz。解关于非负数 $\|e\|$ 的二次不等式得

$$
\|x-x_*\|\le\frac{R+\sqrt{R^2+4mn\tau^2}}{2m}.
$$

按 $H_\tau$ 的线性误差界再加正乘积路径的偏差，也能得到 $R/m+\sqrt{n/m}\,\tau$；上式不大于后者，因为 $\sqrt{R^2+4mn\tau^2}\le R+2\sqrt{mn}\,\tau$。这说明实际监控原变量残差时不必先把光滑系统解到机器零。

## 157.2 同一点的两个线性方程是怎样相接的

以下设 $F(x)=Ax+b$ 为仿射场、$(A+A^T)/2\succeq mI$、$\|A\|\le L$，固定 $a>0$。给定任何严格正的 $x$，令 $\mu=\sqrt a\,\tau$，并做坐标变换

$$
z_j=x_j-\frac{a\tau^2}{x_j},\qquad
T=\operatorname{diag}\left(\frac{\tau^2}{x_j^2}\right),\qquad
D=(I+aT)^{-1}.
$$

由正部平滑式或逐坐标求反，$x=p_\mu(z)$；变换的 Jacobian 为 $I+aT$，所以 $D$ 是反变换在 $z$ 的 Jacobian。记 $J=A+T$ 为 $H_\tau$ 的导数，$g_\mu(z)=\Phi_{\mu,a}(z)-a\beta$，$G=I-D+aAD$。代入无需 $x$ 已近似满足方程，就有

$$
g_\mu(z)=aH_\tau(x),\qquad a JD=G .
$$

第二式因为 $aT D=I-D$。$J$ 仍强单调（其对称部分至少为 $mI$），因此 $J$、$D$、$G$ 均可逆。设 $p$ 为方程变量的 Newton 步，$u$ 为原变量的 Newton 步，则

$$
Gp=-g_\mu(z)\quad\Longleftrightarrow\quad
Ju=-H_\tau(x),\qquad u=Dp .
$$

这是**线性化方向**之间的等价，不是两个非线性更新相等。原坐标一步走到 $x+Dp$；方程坐标走到 $z+p$ 再变回 $p_\mu(z+p)$，一般会差二阶项。后者始终严格正，前者若步长过大可能越过正域。

记 $E=D^{1/2}$，则[第155章](155_square_root_balancing_normal_map_newton_systems.md)的平衡矩阵 $M=I-D+aEAE$ 在这里还有另一种表达：

$$
M=aEJE .
$$

这是因为对角 $T,E$ 可交换、$a ETE=aTD=I-D$。所以原变量中很大的对角障碍项，在 $M$ 里只是谱属于 $[0,1]$ 的一部分。$M$ 的强单调下界 $\min(1,am)$ 和范数上界不依赖 $\tau$ 或当前 $x$ 的最小坐标。

## 157.3 辅助求解误差不宜用逆平方根放回去

欲近似解原变量 Newton 方程，令 $r=-aH_\tau(x)$，并对 $M y=Er$ 得到近似解 $\widetilde y$，残差记为 $e=M\widetilde y-Er$。直接采用 $\widetilde u=E\widetilde y$ 时，

$$
J\widetilde u+H_\tau(x)=a^{-1}E^{-1}e.
$$

因为 $aEJE=M$，乘 $E^{-1}$ 就得到该式；这里 $\tau>0$ 且 $x>0$，虽保证 $E^{-1}$ 存在，却可能有很大范数。因此“小辅助残差”不能直接当成“小障碍残差”。

改用第155章的恢复：令 $B=aA-I$、$\widetilde p=r-BE\widetilde y$，再设 $\widetilde u=D\widetilde p$。由残差传递等式与 $aJD=G$，有

$$
J\widetilde u+H_\tau(x)=a^{-1}(G\widetilde p-r)=-a^{-1}BEe.
$$

于是其范数至多 $\|B\|\|e\|/a$，无需除以一个可能很小的平方根。这两个恢复方式在辅助方程精确求解时相同（此时 $y=Ep$），但近似求解时第一种多出坐标放大的风险。原变量接下来走多远，仍须另外认证严格正性。

## 157.4 一个对角条件数发散的例子

令 $F(x)=x+(1,0)^T,\beta=0,a=1$，原解为零。正乘积解的第一坐标满足 $x_{\tau,1}(x_{\tau,1}+1)=\tau^2$，第二坐标是 $x_{\tau,2}=\tau$。从第一式，

$$
x_{\tau,1}=\frac{2\tau^2}{1+\sqrt{1+4\tau^2}},\qquad
\frac{x_{\tau,1}}{\tau^2}\longrightarrow1 .
$$

因此在 $x_\tau$，原变量导数 $J$ 是对角矩阵，两项为 $1+\tau^2/x_{\tau,1}^2=2+1/x_{\tau,1}$ 和 $2$。欧氏条件数为 $1+1/(2x_{\tau,1})$，乘 $\tau^2$ 后趋于 $1/2$。虽然 $\|J^{-1}\|=1/2$ 不动，正向范数发散，条件数仍变差。平衡系统恰为 $M=I$，因为 $aA=I$。这里用变量重排消除的是迭代线性系统的尺度不均，不是把接近边界的正乘积问题改成了另一条路径。

## 习题

<div data-mb-exercise="ch157-ex01">

对 $n=1,F(x)=x,\beta=0$，取 $x\ge\tau>0$ 并记 $R=H_\tau(x)$。证明第157.1节合并后的误差上界恰取等，并与 $R+\tau$ 比较：什么情形下两条上界不同？

</div>

<div data-mb-exercise="ch157-ex02">

在 $F(x)=x-2,\beta=0,\tau=1/2$ 的一维例中，取试点 $x=2$。算出 $H_\tau(x)$ 和准确的 $x_\tau$，并用两个距离证书分别核对到 $x_\tau$、到 $x_*$ 的距离。说明有障碍残差并不一定意味着试点离原解很远。

</div>

<div data-mb-exercise="ch157-ex03">

令 $n=1,A=a=1$，视 $D\in(0,1)$ 为某个正状态的坐标斜率。若辅助系统算出的残差为 $e\ne0$，分别核对用 $E\widetilde y$ 和用无除法恢复得到的两种原变量线性残差。取 $D\downarrow0$，比较误差放大。

</div>

<div data-mb-exercise="ch157-ex04">

取 $a=\tau=1$、$A=\begin{pmatrix}2&-1\\1&2\end{pmatrix}$、$x=(1,2)^T$、$b=\beta=0$。算出 $z,D,J,G$，解原变量 Newton 方程，并用方程变量的步核对同一方向。

</div>

<div data-mb-exercise="ch157-ex05">

在一维 $F(x)=x$、$\beta=0,a=1,\tau=1$，将方程变量的当前值取为 $z=2$。求平滑法映射的 Newton 步 $p$、原变量当前值 $x$ 和它的 Newton 方向 $u$。比较 $x+u$ 与 $p_1(z+p)$，说明线性化方向等价为何不能改写成非线性更新相等。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十七章)
