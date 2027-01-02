# 第二十八章　没有向量相减，曲线还能有速度吗

在赋范线性空间中，曲线速度可由位置向量的差商定义；一般度量空间中则未必存在向量减法。曲线长度仅依赖于距离，因此可以研究其瞬时距离变化率，并建立长度的积分表达式。本章利用曲线像中的可数稠密集，以实值距离函数恢复度量，再借助一元绝对连续函数的微积分理论建立度量导数。

## 28.1 能走多远，先由一个可积函数控制

令 $(X,d)$ 为度量空间，$a\le b$，$\gamma:[a,b]\to X$。本章使用《测度与积分》[第十八章的勒贝格点定理及一维绝对连续函数的积分基本定理](../measure-and-integration/18_singular_measure_derivatives_and_absolute_continuity.md)。若 $a=b$，曲线长度规定为零，各几乎处处的断言为空；以下讨论 $a<b$。若存在非负 $g\in L^1(a,b)$，使
$$
                  d(\gamma(s),\gamma(t))\le\int_s^t g(r)\,dr
                              \qquad (a\le s\le t\le b),
 \tag{28.1}
$$
称 $\gamma$ 为绝对连续曲线。由于可积函数的积分具有绝对连续性，该条件蕴涵曲线连续；若曲线的 Lipschitz 常数为 $K$，可以取 $g\equiv K$。定义曲线在子区间上的长度为
$$
       \operatorname{Len}_{[s,t]}(\gamma)
             =\sup_{\{u_i\}}\sum_i d(\gamma(u_i),\gamma(u_{i-1})),
$$
上确界取遍区间 $[s,t]$ 的全部有限分割（若 $s=t$，定义长度为零）。在分割中增加节点不减少距离之和：对 $s\le u\le t$，在任意分割中加入 $u$ 后分成两段作上界，得到总长度至多为两段长度之和；反向由合并两段的任意分割、再取各自上确界得到，亦允许无穷值。由 (28.1) 逐段求和，$\operatorname{Len}_{[s,t]}\le\int_s^t g$。

**定理 28.1（度量导数和弧长积分）。** 对绝对连续曲线，极限
$$
                 |\dot\gamma|(t)=
                 \lim_{\substack{h\to0\\ t+h\in[a,b]}}
                  \frac{d(\gamma(t+h),\gamma(t))}{|h|}
 \tag{28.2}
$$
在几乎处处的时刻存在。该量具有可测代表元，并且是 (28.1) 中几乎处处最小的非负可积控制函数，并满足
$$
           \operatorname{Len}_{[s,t]}(\gamma)=
                         \int_s^t |\dot\gamma|(r)\,dr .
 \tag{28.3}
$$

**证明。** 曲线像是一个紧度量空间，选其中一个可数稠密集 $(q_j)$。实值距离函数 $u_j(t)=d(\gamma(t),q_j)$ 满足 $|u_j(t)-u_j(s)|\le\int_s^t g$（$s\le t$）。对有限族内部互不相交的参数区间作和，由 $g$ 的积分绝对连续性可知每个 $u_j$ 都绝对连续；在 $g$ 的勒贝格点及 $u_j$ 的可导点取差商极限，得 $|u_j'|\le g$ 几乎处处。取各导数存在且相应估计成立的公共满测度集，令 $m(t)=\sup_j|u_j'(t)|$，在其余零测集上置零。由于实值可导函数的导数可由可测差商极限表示，$m$ 可测；由 $0\le m\le g$ 几乎处处，$m$ 可积。由每个 $u_j$ 的绝对连续性及积分基本定理，$|u_j(t)-u_j(s)|\le\int_s^t|u_j'|\le\int_s^t m$（$s\le t$）。稠密性还使
$$
     d(\gamma(t),\gamma(s))=\sup_j|u_j(t)-u_j(s)|
                              \le\int_s^t m(r)\,dr .
 \tag{28.4}
$$
等号的一侧由反三角不等式得到，另一侧可选取 $q_j$ 趋近于 $\gamma(s)$ 来取到极限；不需要整个空间都可分。

在所有 $u_j$ 有导数且 $t$ 为内点、为 $m$ 的勒贝格点并属于上述公共满测度集时，(28.4) 除以 $|h|$ 给极限上界 $m(t)$。反过来，$d(\gamma(t+h),\gamma(t))\ge |u_j(t+h)-u_j(t)|$ 对任意 $j$ 成立，先取极限下界再取 $j$ 的上确界，得到相同的下界 $m(t)$。所以 (28.2) 存在且等于 $m(t)$。由 (28.4)，它可以取代 (28.1) 的控制函数；任取另一非负可积控制函数 $\widetilde g$，在其勒贝格点处用相应的 (28.1) 对距离差商作上界，即得 $m\le\widetilde g$ 几乎处处。

最后令 $s_\gamma(t)=\operatorname{Len}_{[a,t]}(\gamma)$。长度的可加性给出 $s_\gamma(t)-s_\gamma(s)=\operatorname{Len}_{[s,t]}(\gamma)\le\int_s^t g$（$s\le t$），故 $s_\gamma$ 非降且绝对连续。比较 $t$ 与 $t+h$ 两端的距离和该段长度，得 $|\dot\gamma|\le s_\gamma'$ 几乎处处。反过来由 (28.4) 累加每段长度得 $s_\gamma(t)-s_\gamma(s)\le\int_s^t m$。由 $s_\gamma$ 的积分基本定理及 $m\le s_\gamma'$ 几乎处处，得到 $\int_s^t m\le s_\gamma(t)-s_\gamma(s)$；与上述反向不等式合并即得 (28.3)。$\square$

在赋范线性空间中，若通常的向量导数存在，由范数的连续性知 (28.2) 即为该导数的范数。上述证明只依赖于实值距离函数，并不使用向量导数。更一般的曲线框架可参看 [Ambrosio、Gigli、Savaré 的度量梯度流专著](https://doi.org/10.1007/978-3-7643-8722-8)。

## 28.2 把经过的路程当作新的钟

**推论 28.2（弧长重参数）。** 设 $\gamma$ 为绝对连续曲线。若 $L=\operatorname{Len}_{[a,b]}(\gamma)>0$，存在唯一 $1$-Lipschitz 曲线 $\widehat\gamma:[0,L]\to X$，使 $\gamma(t)=\widehat\gamma(s_\gamma(t))$。它在每个 $[v_1,v_2]\subset[0,L]$ 上的长度均为 $v_2-v_1$，因此度量速度几乎处处为一。

**证明。** 若 $s_\gamma$ 在两个时刻的值相同，这段的长度为零，因而两端曲线点相同。故规定 $\widehat\gamma(s_\gamma(t))=\gamma(t)$ 可得到良定义的函数，并因 $s_\gamma$ 连续地取遍整个区间而唯一。原曲线两点的距离不超过两时刻之间的曲线长度，故新参数下为 $1$-Lipschitz。对 $v_1<v_2$ 选择两个原时刻 $s,t$ 对应这两值；由于 $s_\gamma$ 非降，有 $s<t$。将原曲线上该段的任意分割用 $s_\gamma$ 映到新参数中，重复的参数值仅保留一次；折线长度不变，故原段长度 $v_2-v_1$ 不大于新段长度。反向由 $1$-Lipschitz 不等式得到。由 (28.3) 对各子区间积分可知新速度为一几乎处处。若 $L=0$，原曲线为常值，可将新参数区间取为单点集。$\square$

## 28.3 加密采样不一定要继承原来的节点

**命题 28.3（细网格折线追到总长度）。** 若 $\gamma:[a,b]\to X$ 连续，则对任意一列最大参数间隔趋于零的分割，其折线长度趋于 $\operatorname{Len}_{[a,b]}(\gamma)$，允许极限为无穷。

**证明。** 给定一个固定分割 $P$，将其 $m$ 个内部节点加入一个最大间隔为 $h$ 的分割。用 $\omega_\gamma(h)=\sup\{d(\gamma(s),\gamma(t)):s,t\in[a,b],\ |s-t|\le h\}$ 记连续模，由紧区间上一致连续性知其在 $h\downarrow0$ 时趋于零。每次插点增加的折线长度至多 $2\omega_\gamma(h)$，因为被切开的那段原本属于长度为 $h$ 的参数区间。所得联合分割又比 $P$ 细，所以新网格原先的折线长度至少是 $P$ 的折线长度减 $2m\omega_\gamma(h)$。固定 $P$ 令 $h\to0$，可知任意网格趋零的分割列所对应长度的下极限至少为 $P$ 的距离之和；再对 $P$ 取上确界。另一方面，各和均不超过总长度，此即所需结论；若上确界无穷，下极限亦无穷。$\square$

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1** 给 $\mathbb R^2$ 用最大范数，取 $\gamma(t)=(t,t^2)$、$0\le t\le1$。求这条曲线的度量速度和总长度。说明结果为什么不必等于同一曲线的欧氏弧长。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2** 取 $\gamma(t)=(1-|1-t|,0)$、$0\le t\le2$，用欧氏距离。求速度、曲线长度和像集直径；解释回到起点为何不能让积分长度消失。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3** 对实线上的 $\gamma(t)=(t-1)_+$、$0\le t\le2$，求 $s_\gamma$ 与 $\widehat\gamma$。为何 $s_\gamma$ 不单射仍然可以重参数化？

</div>

<div data-mb-exercise="ch28-ex04">

**28.4** 若 $\phi:X\to\mathbb R$ 是 $K$-Lipschitz，证明对任意绝对连续曲线有 $|(\phi\circ\gamma)'|\le K|\dot\gamma|$ 几乎处处。给出一个实值 Lipschitz 复合函数导数恒为零，而原曲线度量速度非零的例子。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5** 在实线上把距离改成 $d_\alpha(x,y)=|x-y|^\alpha$，$0<\alpha<1$，仍取 $\gamma(t)=t$、$0\le t\le1$。证明该曲线连续但长度无穷，也不可能满足 (28.1)。计算它在每个内部时刻的距离差商。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
