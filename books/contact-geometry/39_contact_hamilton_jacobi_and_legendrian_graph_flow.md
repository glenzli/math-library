# 第三十九章　沿接触 Hamilton 流移动一张函数图像，什么时候会失去单值性

在一阶喷流空间中，每个光滑函数连同它的导数给一张 Legendrian 图像。接触 Hamilton 流一定保持 Legendrian 性，但它可能将原来垂直投影下单值的图像折成多值前沿。我们将从接触向量场推导图像函数必须满足的 Hamilton–Jacobi 方程，说明它与特征线的常微分方程完全对应，并找出单值图能维持到何时的精确微分条件。

## 39.1 喷流空间的接触方程与符号约定

令 $Q$ 为一个 $n$ 维光滑流形，在 $J^1Q=T^*Q\times\mathbb R$ 上用局部坐标 $(q,p,z)$，标准接触形式为

$$
\alpha=dz-\sum_{i=1}^n p_i\,dq_i,\qquad R=\partial_z.
$$

每个光滑函数 $u:Q\to\mathbb R$ 的一阶喷流图

$$
j^1u=\{(q,du(q),u(q)):q\in Q\}
$$

恰具有 $\alpha$ 拉回为零的性质，故是 Legendrian 子流形。反过来，任一 Legendrian 子流形若在底空间投影局部为微分同胚，便可写成 $(q,p(q),z(q))$，由 $dz-p\,dq=0$ 得 $p=dz$，局部就是 $j^1z$。

按[第 4 章接触 Hamilton 场的约定](04_contact_hamiltonians_and_symplectization.md)，$\alpha(X_H)=H$，$\iota_{X_H}d\alpha=H_z\alpha-dH$。这里允许 $H=H(t,q,p,z)$ 随时间光滑变化；在每个时刻固定 $t$ 作空间微分，得到特征系

$$
\boxed{
\dot q=-H_p,\qquad
\dot p=H_q+pH_z,\qquad
\dot z=H-p\cdot H_p .
}
\tag{39.1}
$$

这个符号约定使高度函数 $H=z$ 对应 $(q,p,z)\mapsto(q,e^t p,e^t z)$，与第 4 章一致。若另用 $\alpha(X_H)=-H$ 的定义，相应 Hamilton–Jacobi 方程的符号会相反，不能在同一计算中混用。

## 39.2 图像演化恰对应 Hamilton–Jacobi 方程

令流作用在初始 $j^1u_0$ 上。接触同位拉回 $\alpha$ 为正倍数，因此其像 $\Lambda_t$ 始终是 Legendrian。假设在某个时间区间内 $\Lambda_t$ 仍为单值喷流图 $j^1u(t,\cdot)$。固定底点 $q$，取图嵌入

$$
\Psi_t(q)=(q,d_q u(t,q),u(t,q)).
$$

同一子流形的运动可由原特征线流参数化，或由固定底点的图参数化；二者速度只差一个切于 $\Lambda_t$ 的向量，而 $\alpha$ 对这类向量恒为零。因此图速度与接触 Hamilton 速度的收缩相等：

$$
\alpha(\partial_t\Psi_t)=\partial_t u
=\alpha(X_H)=H(t,q,d_q u,u).
$$

故有接触 Hamilton–Jacobi 方程

$$
\boxed{\partial_t u=H(t,q,d_q u(t,q),u(t,q)).}
\tag{39.2}
$$

反过来，若 $u$ 是一个足够光滑的经典解，令底点沿 $\dot q=-H_p(t,q,d_q u,u)$ 行走，置 $p(t)=d_q u(t,q(t))$、$z(t)=u(t,q(t))$。对 (39.2) 在 $q$ 上求导，

$$
\partial_t p=H_q+(D_qp)H_p+pH_z .
$$

沿底点轨道的导数中 $(D_qp)\dot q$ 恰与中间项抵消，给 $\dot p=H_q+pH_z$。同时 $\dot z=\partial_t u+p\cdot\dot q=H-p\cdot H_p$。所以 $(q,p,z)$ 正满足 (39.1)，由特征常微分方程唯一性，它必为从原初始喷流出发的那条接触轨道。

于是，在光滑单值图存在的范围内，接触特征线构造与经典 Hamilton–Jacobi 解逐点等价，而非两种互不相干的构造。

## 39.3 投影 Jacobian 何时使图坐标失效

以初始底点 $a$ 为参数，设完整接触流所给的 Legendrian 嵌入为

$$
a\longmapsto (q_t(a),p_t(a),z_t(a)).
$$

若 $D_aq_t$ 在一点可逆，由逆函数定理可用 $q$ 代替 $a$ 作局部参数。又因该子流形是 Legendrian，在固定 $t$ 有

$$
D_a z_t=p_t^{\mathsf T}D_aq_t.
$$

代入参数反解就得到 $p_t=d_q z_t$，故在此附近确为单值一阶喷流图。若 $D_aq_t$ 失去秩，则存在非零切向量 $v$ 满足 $D_aq_t(v)=0$，同时 $D_a z_t(v)=0$。由于完整流映射是微分同胚、初始喷流是嵌入满秩，不能让全部导数都为零，所以 $D_a p_t(v)\ne0$。现有 Legendrian 子流形在该点存在非零垂直动量切向量，无法写成光滑喷流图；失效的是图投影坐标而非整个接触流。

若底空间为连通紧平坦环面，初始完整图的流定义在统一时间区间内，且对某时刻 $D_aq_t$ 处处可逆，则 $q_t$ 为一个局部微分同胚，因紧性为覆盖；同位于恒等使它有拓扑度一（保持定向的局部微分同胚），所以覆盖只有一层，恰为全局微分同胚。于是只要投影 Jacobian 一直非退化，整个演化图始终是同一个全局单值经典解。这一全局结论利用了紧环面的拓扑；在开区域上只由局部 Jacobian 非零不能直接推出全局单射。

图投影的临界值集合常称为焦散。Legendrian 在其附近可能仍平滑，甚至函数前沿 $z$ 在某处保留一些可微性质，但不能未经检查认作一张全局经典解。上一章的零层特征场和这里的喷流运动也应区分，后者是在接触流下移动一个 $n$ 维 Legendrian。

## 39.4 三种显式演化及与保辛情形的区别

先取 $H=z$，由 (39.1) 有 $q_t=a,p_t=e^tdu_0(a),z_t=e^tu_0(a)$，图始终单值，(39.2) 化为 $\partial_tu=u$，解 $u=e^t u_0$。

若 $H=V(q)$ 只依赖底点，则 $\dot q=0,\dot p=dV,\dot z=V$，故 $u(t,q)=u_0(q)+tV(q)$。这个流严格保持接触形式，因为 $H_z=0$。

若 $H=-\tfrac12|p|^2$，在平坦底空间上，特征系为 $\dot q=p,\dot p=0,\dot z=\tfrac12|p|^2$。从初始喷流出发，

$$
q_t(a)=a+t\nabla u_0(a),\quad p_t(a)=\nabla u_0(a),
\quad z_t(a)=u_0(a)+\tfrac t2|\nabla u_0(a)|^2 .
\tag{39.3}
$$

所以投影可逆的局部条件为 $\det(I+tD^2u_0(a))\ne0$。若初始 Hessian 有负特征值，某些正时刻这个条件会失败。完整向量场则是一个完全光滑的剪切型流：它只是让一批初始方向的底点合并在同处。下一章将加入依赖高度的阻尼项，精确说明图的失效时间如何改变，并在图失效后给出一种由变分原理选出的单值函数。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 从 $\alpha=dz-p\,dq$、$\iota_{X_H}d\alpha=H_z\alpha-dH$ 独立推导 (39.1) 的三个分量（先在一个底变量的情形，再说明多变量推广）。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对 $H(t,q,p,z)=a(t)z+b(t)$，其中 $a,b$ 为光滑实时间函数，求初始函数 $u_0(q)$ 的图演化 $u(t,q)$，并计算动量分量。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在 $\mathbb R$ 上取 $H=-p^2/2$、$u_0(a)=-a^2/2$。写特征线 $(q_t,p_t,z_t)$，求首次正时刻投影奇异的位置与时间，并证明完整 Legendrian 在该时刻未失去浸入性。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 在平坦环面上有光滑 Legendrian 嵌入由初始喷流随接触流得到。若其底投影在每点的微分皆为可逆，证明它实际是全局单值喷流图，而非多层无奇点覆盖。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 设 $H(t,q,p,z)=-v(t)\cdot p$，其中 $v(t)$ 是平坦环面上的常空间向量。求经典 Hamilton–Jacobi 解，并解释为何所有特征线的底投影始终可逆。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
