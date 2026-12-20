# 第二章　面积驻点何时真的稳定

把一张薄膜的边沿扣在略微倾斜的框上，让它先铺成平面。可以从这个位置轻轻顶起膜内的一小块，也可以把同一块往下压。假如无论怎样轻推，面积的一阶变化都是零，能就此断定平膜最省面积吗？还不能。把面积画成扰动参数的函数，峰顶和谷底都可能有水平切线。还有一个更实际的疑问：即使每次轻推都让面积增加，大幅度改动会不会反而省下面积？

第一章 1.4 在避开轴线、能选定光滑方位角分支的底域上，把螺旋面写成了高度图像。这里仍用高度描述曲面，但比较的图像有同一个底域，边沿也保持原位。要回答上面两个问题，先得算出面积的二次项，再看离开原图像以后，沿途的二阶导数会不会变号。

## 2.1 把面积再展开一项

底域 $\Omega\subset\mathbb R^2$ 取非空、有界、连通开集，边界由有限条互不相交的分段 $C^1$ 正则简单闭曲线组成。记 $C^k(\overline\Omega)$ 为在闭域的某个开邻域上有 $C^k$ 延拓的函数。按第一章 1.1 的图像面积公式，对 $u\in C^1(\overline\Omega)$，其高度图像在欧氏度量下的面积为
$$
A[u]=\int_\Omega F(\nabla u)\,dx\,dy,\qquad
F(p)=\sqrt{1+|p|^2},\quad p\in\mathbb R^2.
$$
以下省略平面积分的积分元 $dx\,dy$。梯度只对底域坐标求取。

**定义 2.1（固定边界驻点与二阶稳定）。** 给定连续边值 $\varphi:\partial\Omega\to\mathbb R$，令
$$
X_\varphi=\{u\in C^1(\overline\Omega):u|_{\partial\Omega}=\varphi\}.
$$
对 $u,h\in C^1(\overline\Omega)$，记 $t\mapsto A[u+t h]$ 在 $0$ 处的一阶、二阶导数为 $L_u[h]$、$Q_u[h]$。在固定边界问题中，允许方向是满足 $h|_{\partial\Omega}=0$ 的 $h$；对这样的 $h$ 和任意实数 $t$，若 $u\in X_\varphi$，则 $u+t h\in X_\varphi$。若 $L_u[h]=0$ 对所有允许方向成立，称 $u$ 是固定边界驻点。若驻点还满足所有允许方向上 $Q_u[h]\ge 0$，称它二阶稳定；若每个非零允许方向上都有 $Q_u[h]>0$，称它严格二阶稳定。

沿用第一章 1.2 的求导，对任意 $u,h\in C^1(\overline\Omega)$ 有
$$
L_u[h]=\int_\Omega B(\nabla u)\cdot\nabla h,\qquad
B(p)=\frac{p}{\sqrt{1+|p|^2}}.
\tag{2.1}
$$
这一步不要求 $h$ 在边界上为零：$F(\nabla u+t\nabla h)$ 对 $t$ 的导数在闭域与任一紧参数区间的乘积上连续，故求导差商在底点上一致收敛，可以在积分内求导。再按第一章 1.2–1.3 的散度计算，若另有 $u\in C^2(\overline\Omega)$，记 $B_u=B(\nabla u)$，则
$$
L_u[h]=-\int_\Omega h\,\operatorname{div}B_u
+\int_{\partial\Omega}h\,B_u\cdot\nu\,ds,
\tag{2.2}
$$
其中 $\nu$ 是边界光滑段上的外单位法向，$ds$ 是弧长元。

因此，在这个 $C^2$ 条件下，$u\in X_\varphi$ 是驻点当且仅当 $\operatorname{div}B_u=0$ 在 $\Omega$ 内成立。充分性来自式（2.2）中两项都为零。若散度在一点 $z_0$ 非零，就能在其附近取一个散度始终同号的闭圆盘，半径记作 $\rho$。取 $h(z)=(\max\{\rho^2-|z-z_0|^2,0\})^2$，它是边界为零的 $C^1$ 扰动，却使式（2.2）的内部积分非零。二阶面积计算则不需要 $u$ 有二阶空间导数。

**命题 2.2（二阶项与余项）。** 设 $\Omega\subset\mathbb R^2$ 为非空有界开集，$u,h\in C^1(\overline\Omega)$。函数 $t\mapsto A[u+t h]$ 二次连续可微，且
$$
Q_u[h]=\int_\Omega H_{\nabla u}(\nabla h),\qquad
H_p(q)=\frac{|q|^2}{\sqrt{1+|p|^2}}
-\frac{(p\cdot q)^2}{(1+|p|^2)^{3/2}}.
$$
对每个 $t\in\mathbb R$，
$$
\begin{aligned}
A[u+t h]&=A[u]+tL_u[h]+\frac{t^2}{2}Q_u[h]+R_{u,h}(t),\\
|R_{u,h}(t)|&\le \frac{|t|^3}{2}\int_\Omega|\nabla h|^3.
\end{aligned}
\tag{2.3}
$$

**证明。** 固定 $p,q\in\mathbb R^2$，写 $g(s)=F(p+s q)$，并记 $W=\sqrt{1+|p+s q|^2}$、$a=(p+s q)\cdot q$。由 $W'=a/W$ 和 $a'=|q|^2$，
$$
g'(s)=\frac aW,\qquad
g''(s)=\frac{|q|^2}{W}-\frac{a^2}{W^3},\qquad
g'''(s)=-\frac{3a}{W^3}\left(|q|^2-\frac{a^2}{W^2}\right).
$$
因为 $|a|\le W|q|$ 且 $W\ge 1$，括号内的量介于 $0$ 和 $|q|^2$ 之间，所以 $|g'''(s)|\le 3|q|^3$。

代入 $p=\nabla u$、$q=\nabla h$ 后，前两阶导数在闭域与每个紧参数区间的乘积上连续。由中值定理和一致连续性，两次求导都可以移入有限面积的积分，给出式（2.1）及所述的 $Q_u[h]$。再在每个底点对 $g$ 使用一元泰勒公式。连接 $0$ 与 $t$ 的区间上，三阶导数的上界给出不超过 $|t|^3|q|^3/2$ 的余项绝对值。积分即得式（2.3）。

## 2.2 斜率怎样影响二阶项

$H_p(q)$ 有一个减项。原图像已经很陡时，沿原来的坡向再改一点坡度，与朝横向改同样多，面积的反应并不一样。关键是减完以后还剩多少。

**命题 2.3（二阶变分的上下界）。** 设 $\Omega\subset\mathbb R^2$ 是非空有界连通开集，$u,h\in C^1(\overline\Omega)$，记 $M_u=\max_{\overline\Omega}|\nabla u|$。则
$$
\frac{1}{(1+M_u^2)^{3/2}}\int_\Omega|\nabla h|^2
\le Q_u[h]\le \int_\Omega|\nabla h|^2.
\tag{2.4}
$$
若 $h|_{\partial\Omega}=0$ 且 $h\not\equiv 0$，则 $Q_u[h]>0$。因此任一固定边界驻点都严格二阶稳定。

**证明。** 在命题 2.2 的 $H_p(q)$ 中，若 $p\ne 0$，把 $q$ 拆为平行于 $p$ 的分量 $q_\parallel$ 和垂直于 $p$ 的分量 $q_\perp$。代入 $(p\cdot q)^2=|p|^2|q_\parallel|^2$，得到
$$
H_p(q)=\frac{|q_\parallel|^2}{(1+|p|^2)^{3/2}}
+\frac{|q_\perp|^2}{(1+|p|^2)^{1/2}}.
$$
若 $p=0$，直接有 $H_0(q)=|q|^2$，不必选方向。在两种情形下，$H_p(q)$ 都介于 $(1+|p|^2)^{-3/2}|q|^2$ 与 $|q|^2$ 之间。取 $p=\nabla u$、$q=\nabla h$ 后积分，便得式（2.4）。

若 $Q_u[h]=0$，式（2.4）迫使 $\nabla h=0$ 在 $\Omega$ 内处处成立；否则梯度由连续性会在一个小圆盘内给出正的积分。沿小圆盘里的线段积分可知 $h$ 局部常值，再由连通性知它在全域为同一个常数。非空有界开集有边界，所以在 $h|_{\partial\Omega}=0$ 的条件下，这个常数只能是零。

下界里的坡度不能忽略。例如沿 $p=(a,0)$ 的方向取 $q=(1,0)$，$H_p(q)=(1+a^2)^{-3/2}$ 会随 $|a|$ 增大而趋于零。不过，对给定的驻点 $u$，式（2.3）和式（2.4）给出了明确的轻推尺度。令 $c_u=(1+M_u^2)^{-3/2}$，并记 $M_h=\max_{\overline\Omega}|\nabla h|$。对允许方向 $h$，利用 $\int_\Omega|\nabla h|^3\le M_h\int_\Omega|\nabla h|^2$，得到
$$
|t|M_h\le \frac{c_u}{2}
\quad\Longrightarrow\quad
A[u+t h]-A[u]\ge
\frac{c_u t^2}{4}\int_\Omega|\nabla h|^2.
$$
这里控制的是扰动的坡度 $|t|M_h$，不只是高度的改变量。

## 2.3 同边界的整段比较

仅在起点算出正的二阶变分，还不能排除远处有面积更小的图像。这里能走得更远，是因为二阶变分的计算不要求底图本身是驻点。把原图像与任意一张同边界图像用高度插值连起来，沿途每一张图像都适用同一个计算。

**定理 2.4（严格凸性与唯一最小图像）。** 设 $\Omega\subset\mathbb R^2$ 为非空有界连通开集，边界分段 $C^1$，并给定连续边值 $\varphi$。对任意不同的 $u,v\in X_\varphi$ 和 $0<s<1$，
$$
A[(1-s)u+s v]<(1-s)A[u]+sA[v].
$$
若 $u\in X_\varphi$ 是固定边界驻点，则对任意 $v\in X_\varphi$，取 $M=\max\{M_u,M_v\}$，有
$$
\frac{1}{2(1+M^2)^{3/2}}\int_\Omega|\nabla(v-u)|^2
\le A[v]-A[u]\le
\frac12\int_\Omega|\nabla(v-u)|^2.
\tag{2.5}
$$
因此 $u$ 是 $X_\varphi$ 中唯一的面积最小者。反过来，$X_\varphi$ 中的任何面积最小者都是驻点。

**证明。** 记 $w=v-u$，于是 $w$ 在边界上为零。令 $G(s)=A[u+s w]$。对每个 $s\in[0,1]$，以 $u+s w$ 为底图、以 $w$ 为方向使用命题 2.2，可得 $G''(s)=Q_{u+s w}[w]$。又因为
$$
|\nabla(u+s w)|\le (1-s)|\nabla u|+s|\nabla v|\le M,
$$
命题 2.3 给出
$$
(1+M^2)^{-3/2}\int_\Omega|\nabla w|^2
\le G''(s)\le\int_\Omega|\nabla w|^2.
$$
当 $u\ne v$ 时，$w$ 不是零函数，且由命题 2.3 的零梯度论证，$\int_\Omega|\nabla w|^2>0$。因此 $G'$ 严格递增。分别在 $[0,s]$ 和 $[s,1]$ 上用中值定理，得到
$$
\frac{G(s)-G(0)}s < \frac{G(1)-G(s)}{1-s}.
$$
整理就是严格凸性不等式。

若 $u$ 是驻点，定义 2.1 给出 $G'(0)=L_u[w]=0$。对 $G''$ 积分，或直接分部积分，得
$$
G(1)-G(0)=\int_0^1(1-s)G''(s)\,ds.
$$
将上下界代入，并用 $\int_0^1(1-s)\,ds=1/2$，便得式（2.5）。对不同的 $v$，下界严格为正。反过来，若 $u$ 已是面积最小者，则沿每条允许的直线 $u+t h$，面积在 $t=0$ 处取最小值；由可微性，$L_u[h]=0$。

式（2.5）中的常数可以随比较对象改变，但严格最小对每个不同的同边界图像都成立。定理不保证给定边值一定有最小图像，也不比较不能在同一底域上写成高度函数的曲面。

## 2.4 椭圆里的鼓包与放开的边沿

**例题 2.5（椭圆里的鼓包）。** 取 $\Omega=\{(x,y):x^2/4+y^2<1\}$，令 $u(x,y)=\sqrt3\,x$，并固定它的边值。取 $h(x,y)=1-x^2/4-y^2$。求 $A[u+t h]$ 在 $t=0$ 处的二阶展开，并给出显式的余项界。

**解。** $h$ 在椭圆边界上为零。由于 $\nabla u=(\sqrt3,0)$ 为常向量，$B_u$ 的散度为零，式（2.2）给出 $L_u[h]=0$。底图的面积为 $2|\Omega|=4\pi$。命题 2.3 证明中的分解在这里给出
$$
Q_u[h]=\frac18\int_\Omega h_x^2+\frac12\int_\Omega h_y^2.
$$
作变换 $x=2\xi,\ y=\eta$，椭圆变为单位圆盘 $D$，面积元乘以 $2$，而 $h_x=-\xi$、$h_y=-2\eta$。由对称性及极坐标积分，
$$
\int_D\xi^2=\int_D\eta^2=\frac12\int_D(\xi^2+\eta^2)
=\pi\int_0^1 r^3\,dr=\frac{\pi}{4}.
$$
因此 $\int_\Omega h_x^2=\pi/2$，$\int_\Omega h_y^2=2\pi$，得到 $Q_u[h]=17\pi/16$。又因 $|\nabla h|^2=\xi^2+4\eta^2\le 4$，命题 2.2 给出
$$
A[u+t h]=4\pi+\frac{17\pi}{32}t^2+R(t),\qquad
|R(t)|\le\frac{5\pi}{2}|t|^3.
$$
沿原坡向的坡度改变量，在二阶项里的权重只有横向的四分之一。这个余项界适合判断小扰动；即使 $|t|$ 大到不能用它判定符号，定理 2.4 仍保证只要 $t\ne 0$，面积就严格大于 $4\pi$。

**反例 2.6（只固定一圈边界）。** 在圆环 $\Omega=\{(x,y):2<r<3\}$ 上，令 $r=\sqrt{x^2+y^2}$、$u=\log(r+\sqrt{r^2-1})$。两圈边值都固定为 $u$ 的边值时，$u$ 是唯一的面积最小图像。若只固定内圈 $r=2$，则存在任意小的允许扰动使面积下降。

**证明。** 对 $r$ 求导得 $u_r=1/\sqrt{r^2-1}$。记 $e_r=(x,y)/r$，则 $B_u=e_r/r=(x,y)/r^2$，其散度为 $2/r^2-2(x^2+y^2)/r^4=0$。$u$ 在闭圆环的邻域内光滑，所以由式（2.2）后的驻点判据及定理 2.4，固定两圈时它是唯一最小者。只固定内圈时，可以取 $h=2-r$。它在内圈为零，在外圈为 $-1$，且 $\nabla h=-e_r$。式（2.1）给出
$$
L_u[h]=-\int_\Omega \frac1r=-2\pi.
$$
导数为负，故对充分小的 $t>0$ 有 $A[u+t h]<A[u]$。内部方程没有失效；失效的是把它当成新边界条件下的驻点判据。若连一圈都不固定，还会出现另一种退化：整体抬高不改变任何坡度，也不改变面积。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $u$ 为常数，$h\in C^1(\overline\Omega)$ 在边界上为零。证明对任意实数 $t$，
$$
-\frac{t^4}{8}\int_\Omega|\nabla h|^4
\le A[u+t h]-A[u]-\frac{t^2}{2}\int_\Omega|\nabla h|^2\le 0.
$$
求中间的量除以 $t^4$ 后在 $t\to 0$ 时的极限。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 在本章的底域上取消所有边值限制，把每个 $h\in C^1(\overline\Omega)$ 都作为允许方向。求出全部驻点和全部面积最小者。在这些驻点处，哪些方向的二阶变分为零？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 设 $u,v\in X_\varphi$，且 $u$ 是固定边界驻点。对 $w=u,v$，记图像在同一底点处的向上单位法向为 $N_w=(-\nabla w,1)/\sqrt{1+|\nabla w|^2}$。证明
$$
A[v]-A[u]=\frac12\int_\Omega \sqrt{1+|\nabla v|^2}\,|N_v-N_u|^2.
$$
不用式（2.5）的下界，直接由此判定两张图像面积何时相等。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 在正方形 $\Omega=(0,\pi)^2$ 上，以 $u=0$ 为底图。证明不存在常数 $\rho,c>0$，使每个满足 $\max_{\overline\Omega}|v|<\rho$ 的零边值函数 $v\in C^1(\overline\Omega)$ 都有
$$
A[v]-A[0]\ge c\int_\Omega|\nabla v|^2.
$$
可取 $v_n(x,y)=n^{-1/2}\sin(nx)\sin y$，其中 $n$ 为正整数。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设 $u,v\in C^1(\overline\Omega)$ 各自是固定各自边值时的驻点。若 $u\le v$ 在 $\partial\Omega$ 上成立，证明 $u\le v$ 在 $\Omega$ 内也成立。提示：在两个一阶变分中使用同一个方向 $h=(\max\{u-v,0\})^2$，再比较 $B(\nabla u)$ 和 $B(\nabla v)$。

</div>
