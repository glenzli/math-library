# 第七十二章　活动集 KKT 方程与切向 Hessian 验证

上一章用拉格朗日函数给出了全局下界和精确最优证书。如果一个非线性约束最小点只需局部认证，全拉格朗日 Hessian 未必在所有方向正定；真正重要的是约束面上可行的切向变化及活动不等式的单向变化。本章通过局部坐标解释 KKT 条件，给出严格乘子符号及切向二阶下界的充分性，并把它与前面已证明的区间非线性零点证书联系起来。

## 72.1 局部约束坐标和一阶必要条件

设 $f,h_j,g_i$ 在 $\mathbb R^n$ 的一个开域 $D$ 上二次连续可微，考虑 $h_j=0$、$g_i\le0$ 下的局部最小化。这里若还存在箱约束，可将其端点条件写成额外的线性不等式；不直接假设极小点在开域边界。设 $x_*$ 可行，活动不等式指标集为

$$
\mathcal A=\{i:g_i(x_*)=0\}.
$$

其余不等式在 $x_*$ 处严格负，故由连续性，在足够小邻域内无需再考虑它们。假设等式梯度与活动不等式的梯度线性无关（LICQ）：

$$
\{\nabla h_j(x_*)\}_{j=1}^m\cup
\{\nabla g_i(x_*)\}_{i\in\mathcal A}
\quad\text{线性无关}.
$$

于是 $m+|\mathcal A|\le n$。将这些行向量扩充为 $\mathbb R^n$ 的一组基，取剩余的线性读数 $w(x)$，使坐标映射

$$
\Theta(x)=(h(x),g_{\mathcal A}(x),w(x))
$$

在 $x_*$ 的 Jacobian 可逆。由反函数定理，存在 $x_*$ 附近的局部 $C^2$ 坐标 $(u,v,w)$，其中 $u=h(x)$、$v=g_{\mathcal A}(x)$。通过平移自由坐标，不妨 $x_*$ 对应 $(0,0,0)$。局部约束恰为 $u=0$、$v\le0$（逐坐标），自由坐标 $w$ 允许双向变化。设 $\widetilde f=f\circ\Theta^{-1}$。

若 $x_*$ 是局部最小点，则 $\partial_w\widetilde f(0)=0$，且对每个活动坐标，因只允许 $v_i\le0$ 的方向，有 $\partial_{v_i}\widetilde f(0)\le0$。对约束 $u=0$ 的坐标导数没有符号限制。令 $\alpha=-\partial_u\widetilde f(0)$、$\beta_{\mathcal A}=-\partial_v\widetilde f(0)\ge0$，并对不活动不等式取 $\beta_i=0$。由链式法则，

$$
\nabla f(x_*)+\sum_j\alpha_j\nabla h_j(x_*)+\sum_i\beta_i\nabla g_i(x_*)=0.
$$

联合可行性、乘子非负性和互补条件 $\beta_i g_i(x_*)=0$，即得 Karush–Kuhn–Tucker（KKT）必要条件。LICQ 保证这些活跃乘子唯一，因为梯度线性独立。没有约束资格条件时，局部最小点一般不必拥有这种标准形式的乘子。

## 72.2 严格乘子及切向曲率的充分性

设可行点 $x_*$ 满足 KKT 条件和 LICQ，并且对每个活动不等式乘子有严格性 $\beta_i>0$（严格互补；没有活动不等式时此条件为空）。定义活动与等式的公共切空间

$$
T=\{d:\nabla h_j(x_*)\cdot d=0\ \forall j,\space
\nabla g_i(x_*)\cdot d=0\ \forall i\in\mathcal A\}.
$$

令 $H=\nabla_{xx}^2\mathcal L(x_*,\alpha,\beta)$。若 $d^\top Hd>0$ 对每个非零 $d\in T$ 成立，则 $x_*$ 为严格局部最小点。证明使用上一节的局部坐标。先限制到 $u=v=0$ 的活动约束共同水平面，令 $x(w)=\Theta^{-1}(0,0,w)$。由 $\nabla_x\mathcal L(x_*)=0$，且在这一水平面 $\mathcal L(x(w))=f(x(w))$，复合函数 $f(x(w))$ 在 $w=0$ 的 Hessian 为

$$
(\partial_w x(0))^\top H\,\partial_w x(0).
$$

链式法则中的二阶坐标变换项消失，因为拉格朗日梯度为零。$\partial_w x(0)$ 的列张成切空间 $T$，并且该矩阵在自由坐标方向单射，因此由假设，限制函数在 $w=0$ 的 Hessian 正定。通过连续性和 Taylor 公式，足够小的 $w$ 有 $f(x(w))-f(x_*)\ge c\|w\|^2$，其中 $c>0$（自由维数为零时没有这项）。

现在允许活动不等式向其可行内侧移动，即在局部坐标中 $v\le0$。因每个 $\partial_{v_i}\widetilde f(0)=-\beta_i<0$，由连续性在足够小的坐标箱内存在 $\eta>0$，使其全部满足 $\partial_{v_i}\widetilde f\le-\eta$。对可行 $(0,v,w)$，从 $(0,0,w)$ 到 $(0,v,w)$ 沿直线积分，便有

$$
\widetilde f(0,v,w)-\widetilde f(0,0,w)\ge\eta\sum_{i\in\mathcal A}|v_i|.
$$

二式相加，若点不等于 $x_*$，则 $v\ne0$ 或 $w\ne0$，至少一个差严格正。因此 $x_*$ 是严格局部最小点。这个充分条件需要严格互补与切向正定；若某些活动乘子为零，则临界锥可能大于公共切空间，不能原样套用该证明。

## 72.3 活动集 KKT 方程的区间认证

固定一个候选活动集 $\mathcal A$，把等式与活动不等式集合写成向量

$$
c(x)=(h(x),g_{\mathcal A}(x))\in\mathbb R^s,\qquad
\lambda=(\alpha,\beta_{\mathcal A})\in\mathbb R^s.
$$

候选 KKT 点须解 $n+s$ 维方程

$$
\mathcal K(x,\lambda)=
\begin{pmatrix}
\nabla f(x)+Dc(x)^\top\lambda\\
c(x)
\end{pmatrix}=0.
$$

其 Jacobian 为对称鞍点矩阵

$$
D\mathcal K(x,\lambda)=
\begin{pmatrix}
\nabla^2_{xx}(f+\lambda^\top c)(x)&Dc(x)^\top\\
Dc(x)&0
\end{pmatrix}.
$$

在一个真正满足 LICQ 及切向 Hessian 正定的解处，该 Jacobian 可逆。证明：设 $(v,w)$ 被它送为零，则 $Cv=0$ 且 $Hv+C^\top w=0$，其中 $C=Dc(x_*)$、$H=\nabla^2_{xx}\mathcal L(x_*)$。将第一组方程左乘 $v^\top$ 得 $v^\top Hv=0$（因 $Cv=0$），切向正定给 $v=0$。于是 $C^\top w=0$，由 LICQ 即 $C$ 行满秩，故 $w=0$。因此方阵非奇异。这个证据和前面 Krawczyk 需要的可逆近似 Jacobian 正好相联系。

实际构造数值证书可按以下方式：围绕近似 $(\widehat x,\widehat\lambda)$ 构造箱，在箱上为 $\mathcal K$ 和其 Jacobian 取得可靠区间包围，并使用第66章的 Krawczyk 内含及收缩条件验证根存在与唯一性。此时方程已经保证所有规定的活动约束及等式精确为零。再对该根箱验证不活动的 $g_i$ 区间上端严格小于零、活动乘子的区间下端严格大于零，并验证 LICQ 与切向 Hessian 条件，即可由 72.2 确认根对应严格局部最小点。若只验证 KKT 方程有根，而未核对乘子符号和不活动约束，则无法甚至确认该根是可行的最优性候选者。

## 72.4 两个曲率证书的手算示例

先考虑圆约束 $h(x,y)=x^2+y^2-1=0$ 下最小化 $f=x$。可行点 $(-1,0)$ 处，$\nabla f=(1,0)$、$\nabla h=(-2,0)$，所以乘子 $\alpha=1/2$ 满足驻点方程。此处 $H=\alpha\nabla^2h=I$，切空间为 $v_x=0$，自然正定，所以是严格局部最小。事实上 $x^2+y^2=1$ 直接给 $x\ge-1$，故它也是唯一全局最小点；后者不是仅由局部曲率结论推出。相反，$(1,0)$ 配 $\alpha=-1/2$ 满足 KKT，但切向 Hessian 为负，不能认证为最小，实际为最大点。

再考虑 $g(x,y)=x^2-y\le0$ 下最小化 $f(x,y)=x^2+y-y^2$。在 $(0,0)$ 活动约束梯度为 $(0,-1)$，目标梯度为 $(0,1)$，取 $\beta=1$ 则 KKT 成立且严格互补。其拉格朗日函数为 $2x^2-y^2$，全 Hessian $\operatorname{diag}(4,-2)$ 非正定，但切空间 $v_y=0$ 上严格正定。故由本章条件 $(0,0)$ 是严格局部最小点。也可直接验证：若邻域内可行 $y\ge x^2\ge0$ 且 $y<1/2$，则 $f(x,y)\ge x^2+y/2>0$ 除原点外。但在整个无界可行域中取 $x=0,y\to+\infty$，$f(0,y)=y-y^2\to-\infty$，显然不是全局最小。这说明局部 KKT 加切向曲率证书不等于全局对偶证书。

## 72.5 习题

<div data-mb-exercise="ch72-ex01">

在活动约束梯度线性无关的假设下，用反函数定理的局部坐标推导 KKT 必要条件，并解释乘子符号的来源。

</div>

<div data-mb-exercise="ch72-ex02">

证明严格互补与切向 Hessian 正定的局部最小充分条件，明确复合函数 Hessian 中二阶坐标变换项为何消失。

</div>

<div data-mb-exercise="ch72-ex03">

写出固定活动集的非线性 KKT 方程及其 Jacobian。证明 LICQ 和切向 Hessian 正定时该 Jacobian 非奇异，并说明区间零点存在证书之外还需要核对什么。

</div>

<div data-mb-exercise="ch72-ex04">

对圆约束下最小化 $f(x,y)=x$，解出完整 KKT 方程的驻点与乘子，判断其切向曲率及局部、全局极值性质。

</div>

<div data-mb-exercise="ch72-ex05">

对 $g=x^2-y\le0$ 下的 $f=x^2+y-y^2$，核对原点的 KKT、严格互补、LICQ 和切向曲率，并直接证明其为严格局部最小但不是全局最小。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
