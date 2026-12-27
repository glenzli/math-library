# 第一章　同样的轨迹允许不同的时钟

两个人沿同一条直线前进，一个每秒走同样远，另一个越走越快。他们画出的轨迹相同，速度和加速度的记录却不一样。换一只钟可以消去沿直线的加速度，但无法把一条直线拐向侧面。对两套给定的联络，我们可以先比较沿每个初速度得到的加速度，再问差量能否全由换钟消去。令人省力的是，无挠条件把这些逐方向的比较压成一个能由迹计算的一形式。

## 1.1 换参能改动哪个方向的加速度

设 $M$ 是正维光滑流形，$\nabla$ 为 $TM$ 上的光滑线性联络。正则曲线 $\gamma:I\to M$ 的协变加速度写为 $\nabla_{\dot\gamma}\dot\gamma$，表示沿曲线对速度作协变求导。它等于零时，$\gamma$ 是以 $t$ 为仿射参数的测地线。若存在保持方向的局部光滑重参数，使曲线成为仿射参数测地线，则称它为该联络的无参数测地线。这里讨论的都是正则局部弧，重参数是导数为正的局部微分同胚。

设 $s=s(t)$，令 $r=ds/dt>0$。用 $\gamma_s$ 表示新参数速度。链式法则和联络的乘积法则给出
$$
\gamma_s=\frac{\dot\gamma}{r},\qquad
\nabla_{\gamma_s}\gamma_s
=\frac{1}{r^2}\nabla_{\dot\gamma}\dot\gamma-\frac{r'}{r^3}\dot\gamma .
$$
因此，若 $\nabla_{\dot\gamma}\dot\gamma=f(t)\dot\gamma$，则新参数的协变加速度为零当且仅当 $r'/r=f(t)$。反过来，若存在这样的参数，上式说明原来的加速度必沿速度方向。方程 $r'/r=f$ 可通过积分取正解，因此这个沿速度的条件也充分。

## 1.2 从逐方向的条件恢复双线性张量

对两个线性联络 $\nabla,\widehat\nabla$，定义 $A(X,Y)=\widehat\nabla_XY-\nabla_XY$。两项的 Leibniz 校正项相消，所以 $A$ 对两个变量均为光滑函数线性，是一个张量。若两联络均无挠，则 $A(X,Y)=A(Y,X)$，因为它们的挠率之差就是 $A(X,Y)-A(Y,X)$。

**引理 1.1（对称双线性映射的射影判据）。** 设 $V$ 是 $n\ge1$ 维实向量空间，$A:V\times V\to V$ 对称双线性。则 $A(v,v)$ 对每个非零 $v$ 都属于 $\mathbb R v$，当且仅当存在唯一的线性泛函 $\alpha$ 满足
$$
A(v,w)=\alpha(v)w+\alpha(w)v .
$$
这个泛函等于 $\alpha(v)=\operatorname{tr}(A(v,\cdot))/(n+1)$。

**证明。** 取基 $(e_i)$，记 $A(e_i,e_i)=a_i e_i$。若 $i\ne j$，把条件用于 $e_i+e_j$，即知 $A(e_i,e_j)$ 在两向量的张成平面内。写它为 $b e_i+c e_j$。再分别要求 $A(e_i+e_j,e_i+e_j)$ 和 $A(e_i-e_j,e_i-e_j)$ 与输入向量共线，得到
$$
a_i+2b=a_j+2c,\qquad a_i-2b=-a_j+2c .
$$
解得 $b=a_j/2$、$c=a_i/2$。定义 $\alpha(e_i)=a_i/2$，便得到所需表达式，包括相等指标。在一维时，这一定义仅用对角项，公式仍成立。反过来，给定这种表达式有 $A(v,v)=2\alpha(v)v$。最后，$w\mapsto\alpha(v)w$ 的迹为 $n\alpha(v)$，而 $w\mapsto\alpha(w)v$ 的迹为 $\alpha(v)$，所以取迹即恢复唯一的 $\alpha$。

## 1.3 无挠联络的射影等价

**定理 1.2（无参数测地线判据）。** 两个光滑无挠联络具有相同的局部无参数测地线，当且仅当有一光滑一形式 $\alpha$ 使
$$
\widehat\nabla_XY=\nabla_XY+\alpha(X)Y+\alpha(Y)X.
$$
这时称它们射影等价。一形式由引理 1.1 的迹公式唯一确定。若 $\gamma(t)$ 是 $\nabla$ 的仿射参数正则测地线，则给定 $s(t_0)$ 与 $r_0>0$，使同一弧成为 $\widehat\nabla$ 测地线的正向换参解满足
$$
\frac{ds}{dt}
=r_0\exp\left(2\int_{t_0}^{t}\alpha_{\gamma(u)}(\dot\gamma(u))\,du\right).
$$

**证明。** 给定某点及非零初速度 $v$，光滑常微分方程局部初值定理给出一条相应的正则 $\nabla$ 测地线。若同一弧也有 $\widehat\nabla$ 仿射参数，换参公式说明 $\widehat\nabla$ 的原参数加速度与速度共线。在初始点它就是 $A(v,v)$，所以引理 1.1 给出所需表达式。对张量取迹是光滑的，故逐点得到的一形式光滑。

反过来，沿任一 $\nabla$ 测地线，有 $\widehat\nabla_{\dot\gamma}\dot\gamma=2\alpha(\dot\gamma)\dot\gamma$。用第一节的换参公式，所需条件是 $r'/r=2\alpha(\dot\gamma)$，积分即为所写解，因 $r>0$ 有光滑逆参数。交换两联络只需把 $\alpha$ 换成 $-\alpha$，故两个方向都成立。若另一组初值为 $\widetilde s(t_0)$ 与 $\widetilde r_0>0$，则积分同一换参率公式得到 $\widetilde s(t)=\widetilde s(t_0)+(\widetilde r_0/r_0)(s(t)-s(t_0))$。因此改变初始速率时缩放的是相对于初始读数的参数差；任意两种这样的仿射参数相差一个斜率为正的仿射变换。

**例 1.3（把轨迹推向侧面）。** 在 $\mathbb R^2$ 的平直联络 $D$ 上，取常对称张量 $A(\partial_x,\partial_x)=\partial_y$，其余基项为零。水平直线用平直参数行进时，在 $D+A$ 下加速度指向 $\partial_y$，无法由换参抵消，所以这两个无挠联络不射影等价。若撤去无挠条件，测地线只能读到差张量的对称部分，因为斜对称部分在 $(\dot\gamma,\dot\gamma)$ 上总为零。

## 1.4 练习

<div data-mb-exercise="pcg01-trace-recovery">

**1.1　从两个迹认出一形式。** 在 $\mathbb R^2$ 令 $e_1=\partial_x,e_2=\partial_y$。给定对称差张量 $A(e_1,e_1)=2xe_1$、$A(e_1,e_2)=e_1+xe_2$、$A(e_2,e_2)=2e_2$。用迹求唯一可能的 $\alpha$，再检查两联络是否射影等价。

</div>

<div data-mb-exercise="pcg01-one-dimension">

**1.2　一维中的换参。** 在实线上，令 $D$ 为平直联络，$\widehat\nabla_{\partial_x}\partial_x=x\partial_x$。沿 $D$ 测地线 $x=t$，求满足 $s(0)=0$、$s'(0)=1$ 的 $\widehat\nabla$ 仿射参数，说明它为何不是原参数的仿射函数。

</div>

<div data-mb-exercise="pcg01-skew-torsion">

**1.3　只改挠率。** 在 $\mathbb R^2$ 的平直联络上加张量 $B(X,Y)=(X^1Y^2-X^2Y^1)\partial_x$。证明新联络与原联络有相同的仿射参数测地线，但两者挠率不同。

</div>

<div data-mb-exercise="pcg01-mixed-direction">

**1.4　只看两条轴不够。** 在 $\mathbb R^2$ 的平直联络上加对称常张量 $A$，其非零基项为 $A(e_1,e_2)=A(e_2,e_1)=e_1$。证明沿两个坐标轴方向的直线仍为测地线，检查沿 $e_1+e_2$ 的直线是否能重参数成为测地线。

</div>

<div data-mb-exercise="pcg01-common-volume">

**1.5　同一份体积形式的限制。** 设 $\nabla,\widehat\nabla$ 射影等价，$\mu$ 是一个处处非零的 $n$ 形式。用联络对 $n$ 形式的乘积法则证明
$(\widehat\nabla_X-\nabla_X)\mu=-(n+1)\alpha(X)\mu$。由此判断两联络都使同一份 $\mu$ 平行时，它们之间还能否有非零的差张量。

</div>
