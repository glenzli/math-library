# 第六章　任意维的外微分与同伦算子

在平面上，$P\,dx+Q\,dy$ 沿一段位移给出一个数，$dx\wedge dy$ 则沿两段位移给出有向面积。到了三维，这两种对象并没有各走各路：同样的规则还能沿三个方向取体积，或把一个三维表达式拉回只有两个参数的曲面。关键是保留方向交换造成的负号，而不是把每种积分各记一套公式。

前几章把闭一形式沿线段积分，从而得到一个势函数。本章先把楔积、外微分和拉回定义到任意次数，再用同一条伸缩同伦构造高次形式的原形式。推导也会说明，为什么闭条件缺失时只积分一次，并不一定能把原形式找回来。

## 6.1 一个交替多线性量怎样写成坐标

设 $V$ 是 $n$ 维实向量空间。一个 $k$ 次交替形式是从 $V^k$ 到 $\mathbb R$ 的多线性函数，交换两个输入时变号。因此只要一组输入线性相关，取值就为零：把其中一个写成其余的线性组合，展开后每项都有重复向量。约定 $0$ 次形式为实数。对一组线性泛函 $\lambda_1,\ldots,\lambda_k$，把 $\lambda_1\wedge\cdots\wedge\lambda_k$ 在 $v_1,\ldots,v_k$ 上的值定义为 $\det(\lambda_i(v_j))$。

选基 $e_1,\ldots,e_n$ 与对偶基 $dx^1,\ldots,dx^n$。用 $I=(i_1<\cdots<i_k)$ 表示有序索引组，记 $dx^I=dx^{i_1}\wedge\cdots\wedge dx^{i_k}$，空索引组对应 $1$。每个 $k$ 次交替形式 $\alpha$ 都唯一写为
$$
\alpha=\sum_{|I|=k} a_I\,dx^I,\qquad
a_I=\alpha(e_{i_1},\ldots,e_{i_k}). \tag{6.1}
$$
因为多线性和交替性使得只需知道它在这些递增基向量组上的取值，而行列式定义给出 $dx^I$ 在对应组上为一，在其余递增组上为零。

**定义 6.1（楔积）。** 对 $k$ 次形式 $\alpha$ 与 $\ell$ 次形式 $\beta$，在 $k+\ell$ 个向量上的楔积按如下规则求值：选出保持原次序的 $k$ 个位置给 $\alpha$，剩余位置也按原次序给 $\beta$；每种选择的贡献乘以把这两组依次移到前后的排列符号，再将所有贡献相加。$0$ 次因子按标量相乘。

这一定义不借坐标。在式（6.1）的基中，$dx^I\wedge dx^J$ 若有重复索引则为零，否则按串接 $I,J$ 到递增序的排列符号取相应基形式。因为对任一递增的输入索引组，楔积求和中只有把 $I,J$ 两组准确分给对应因子的一项可能非零。于是结合律从串接三个列表得到（有重复时两边都为零），而互换两个块产生 $k\ell$ 次交换，给出
$\beta\wedge\alpha=(-1)^{k\ell}\alpha\wedge\beta$。例如 $dx\wedge dy=-dy\wedge dx$，但两个二形式互换没有负号。

在开集上让各 $a_I$ 光滑地随点变化，就得到光滑微分形式。流形上的定义一样，只是把固定向量空间换成每点的切空间，并要求在每张坐标图上系数光滑。流形可带边界，在边界图里光滑按可局部延拓的约定理解。

## 6.2 外微分不用选一个度量

**定义 6.2（坐标公式）。** 对 $\alpha=\sum_I a_I\,dx^I$，用
$$
d\alpha=\sum_I da_I\wedge dx^I,\qquad
da_I=\sum_{j=1}^n\frac{\partial a_I}{\partial x^j}\,dx^j \tag{6.2}
$$
定义 $k+1$ 次形式。$k=0$ 时它是普通微分。用平面的一形式 $P\,dx+Q\,dy$ 代入，可读出 $(Q_x-P_y)\,dx\wedge dy$，与第一章的符号相同。

**命题 6.3（两条微分规则）。** 若 $\alpha,\beta$ 光滑，且 $\deg\alpha=k$，则
$$
d(d\alpha)=0,\qquad
d(\alpha\wedge\beta)=d\alpha\wedge\beta+(-1)^k\alpha\wedge d\beta.
$$

**证明。** 两次微分后，每个系数给出 $\sum_{i,j}\partial_i\partial_j a_I\,dx^i\wedge dx^j\wedge dx^I$；$i=j$ 的项为零，其余按 $(i,j)$ 与 $(j,i)$ 配对，混合导数相同而楔积反号，故抵消。第二式只需对 $a\,dx^I$、$b\,dx^J$ 检查：$d(ab)=b\,da+a\,db$，后一项将 $db$ 从 $dx^I$ 前移到后，正好跨 $k$ 个一形式，产生 $(-1)^k$。

**命题 6.4（拉回与外微分相容）。** 给定光滑映射 $F:M\to N$，在点 $p\in M$ 定义
$$
(F^*\omega)_p(v_1,\ldots,v_k)
=\omega_{F(p)}(dF_pv_1,\ldots,dF_pv_k).
$$
拉回保持楔积，满足复合反序 $(G\circ F)^*=F^*G^*$，并有 $d(F^*\omega)=F^*(d\omega)$。若 $\operatorname{rank}(dF_p)<k$，则 $(F^*\omega)_p=0$。

**证明。** 将 $dF_p$ 代入楔积的每一组输入，逐项得到保持楔积；复合反序由链式法则直接给出。秩不足时，像向量线性相关，交替形式取零。在 $N$ 的坐标 $y^i$ 中，对一个基项有
$$
F^*(a\,dy^{i_1}\wedge\cdots\wedge dy^{i_k})
=(a\circ F)\,dF^{i_1}\wedge\cdots\wedge dF^{i_k},
$$
其中 $F^i=y^i\circ F$。对右边做外微分，命题 6.3 消去了所有 $d(dF^i)$；留下的项正由 $d(a\circ F)=F^*(da)$ 给出。因此外微分与拉回相容。以上证明先在坐标开集作出；将它应用到坐标过渡映射，就说明式（6.2）在重叠图上给出的局部形式能接成流形上的同一个 $d\alpha$。然后一般映射的结论也可逐图核对。

若 $F$ 是两个 $n$ 维开集之间的映射，拉回 $dy^1\wedge\cdots\wedge dy^n$ 所用的是带符号的 $\det DF$，由 $n$ 个一形式的行列式定义得到。这里既没有取绝对值，也没有要求 $F$ 可逆；局部重参数化时怎样与普通面积换元相配，将在下一章用到。相关线性代数与坐标自然性可参阅 [John M. Lee《Introduction to Smooth Manifolds》微分形式一章](https://link.springer.com/chapter/10.1007/978-1-4419-9982-5_14)。

## 6.3 沿同伦的一个方向积分

**定理 6.5（同伦公式）。** 设 $H:[0,1]\times M\to N$ 光滑，记 $H_t(p)=H(t,p)$。对 $N$ 上的任意光滑 $k$ 形式 $\omega$，将它拉回后唯一分成
$$
H^*\omega=\beta_t+dt\wedge\gamma_t,
$$
其中 $\beta_t$、$\gamma_t$ 对应 $M$ 上的 $k$、$k-1$ 次形式，不在自己的输入中使用时间方向。令 $K_H\omega=\int_0^1\gamma_t\,dt$，对零形式约定 $K_H\omega=0$。则
$$
H_1^*\omega-H_0^*\omega=d_M(K_H\omega)+K_H(d_N\omega). \tag{6.3}
$$

**证明。** $\beta_t$ 由将输入限制在 $M$ 的切向得到，所以 $\beta_t=H_t^*\omega$；$\gamma_t$ 是把 $\partial_t$ 放成第一个输入、其余输入取 $M$ 切向时所得的形式。计算拉回形式的微分时，
$$
d_{[0,1]\times M}(H^*\omega)
=d_M\beta_t+dt\wedge\bigl(\partial_t\beta_t-d_M\gamma_t\bigr).
$$
负号来自 $d(dt\wedge\gamma_t)=-dt\wedge d\gamma_t$。由命题 6.4，左边又等于 $H^*d_N\omega$，故其 $dt$ 分量正是用来定义 $K_H(d_N\omega)$ 的那个系数。积分其 $dt$ 系数，按基本定理有 $\int_0^1\partial_t\beta_t\,dt=\beta_1-\beta_0$；$d_M$ 与这段参数积分交换，因为坐标系数光滑，时间区间紧，局部可积分下求导。整理得式（6.3）。零形式时没有 $\gamma_t$，计算仍然成立。

**推论 6.6（星形开集上的 Poincaré 引理）。** 设 $U\subset\mathbb R^n$ 关于 $c$ 星形，且 $1\le k\le n$。任意满足 $d\omega=0$ 的光滑 $k$ 形式 $\omega$ 都可写成 $d\eta$。一个原形式由
$$
\eta_x(v_1,\ldots,v_{k-1})
=\int_0^1 t^{k-1}\,
\omega_{c+t(x-c)}(x-c,v_1,\ldots,v_{k-1})\,dt \tag{6.4}
$$
给出。

**证明。** 用 $H(t,x)=c+t(x-c)$。$H_1$ 是恒等，$H_0$ 是常映射，故在正次数上 $H_0^*\omega=0$；由于 $d\omega=0$，式（6.3）给出 $\omega=d(K_H\omega)$。计算 $\gamma_t$ 时，$\partial_t$ 送到 $x-c$，每个 $v_i$ 送到 $t v_i$，于是得到式（6.4）。这就是第二章线段原函数在更高次数上的版本。闭条件是用来消除 $K_H(d\omega)$ 的；只使用伸缩并不能忽略这一项。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 在 $\mathbb R^3$ 上令 $\alpha=x\,dy+z\,dx$、$\beta=y\,dz$。分别计算 $\alpha\wedge\beta$ 和 $d(\alpha\wedge\beta)$，并用分次乘积规则独立核对后式的符号。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 令 $F(u,v)=(u,v,uv)$，取 $\omega=x\,dy\wedge dz+y\,dz\wedge dx+z\,dx\wedge dy$。求 $F^*\omega$、$d\omega$ 与 $F^*(d\omega)$，说明后一项为何为零而第一项不恒为零。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 令 $\omega=z\,dx\wedge dy+x\,dy\wedge dz-2y\,dz\wedge dx$。检查它闭不闭；用原点为中心的公式（6.4）求一个原形式，并直接对结果微分核对。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 对 $H_t(x,y)=(x+ty,y)$ 与 $\omega=x\,dy$，逐一计算式（6.3）中两个右端项，并解释为何这次不能删去 $K_H(d\omega)$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 令 $F(u,v,w)=(u+v,u-v,w+uv)$，在目标坐标 $(y^1,y^2,y^3)$ 中取 $\omega=y^2\,dy^1\wedge dy^3$。先拉回再求外微分；再先求外微分并用 $\det DF$ 拉回，核对符号与系数。

</div>
