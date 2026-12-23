# 第十一章　速度被横向限制时，约束力如何出现

一只直立滑刀可以沿自己的朝向滑行，却不能在接触点横着滑。若它先原地转四分之一圈，再前进一段，再把朝向转回来，接触点仍可以到达原朝向的侧面。这和「把物体固定在一条直线上」不同：每一瞬间可走的方向受限，却没有一张固定的位置曲面囊括所有可达状态。我们先将「当前允许的速度」写成线性条件，再由理想约束不做虚功，求出维持这个条件所需的反力。

## 11.1　从速度限制求反力

在构形空间的一张坐标图内，令位置 $q\in\mathbb R^d$，速度 $v=\dot q$，约束形如
$$
D(q)v=0,
$$
其中 $D(q)$ 是光滑的 $r\times d$ 矩阵。 假设它处处满行秩，且动能矩阵 $M(q)$ 对称正定。取自治 Lagrange 函数 $L(q,v)=\tfrac12v^{\mathsf T}M(q)v-V(q)$。我们不把速度约束先代入 $L$ 再对任意轨迹变分；Lagrange–d'Alembert 模型要求约束反力与允许的**虚位移** $\delta q\in\ker D(q)$ 的配对为零，所以其协向量属于 $\operatorname{im}D(q)^{\mathsf T}$。这是对理想接触的建模假设，不是任何摩擦力都满足的性质。

把 Euler–Lagrange 方程中不含 $\dot v$ 的项移到右边，记为 $G(q,v)$，即
$$
G_i=\partial_{q_i}L-\sum_{j=1}^d\partial_{q_j}\partial_{v_i}L\,v_j.
$$
于是动力方程为 $M\dot v=G+D^{\mathsf T}\lambda$。

**定理 11.1。** 对任一初始许可速度 $D(q)v=0$，理想反力唯一确定：
$$
\lambda=-\bigl(DM^{-1}D^{\mathsf T}\bigr)^{-1}
\bigl(DM^{-1}G+dD_q[v]\,v\bigr).
$$
配合 $\dot q=v$ 给出局部唯一运动，保持约束，且 $E=v^{\mathsf T}\partial_vL-L$ 沿运动守恒。

**证明。** 时间求导给出 $\frac{d}{dt}(Dv)=D\dot v+dD_q[v]\,v$。代入动力方程并令此导数为零就得到公式。矩阵 $DM^{-1}D^{\mathsf T}$ 正定，因为非零 $z$ 的 $D^{\mathsf T}z$ 非零；所以反力存在且唯一。把公式用于坐标图中的所有 $(q,v)$，得到光滑的一阶系统，并使 $D(q)v$ 恒定，故初始为零即可保持为零。常微分方程局部存在唯一性给出演化，不推出任意时刻都留在这张图中。

能量求导时含 $\dot v$ 的两项抵消，得
$$
\dot E=v^{\mathsf T}
\left(\frac{d}{dt}\partial_vL-\partial_qL\right)
=v^{\mathsf T}D^{\mathsf T}\lambda=0.
$$
反力能改变速度方向，却没有通过许可速度输入功率。$\square$

如果 $D$ 为常矩阵，$dD_q[v]\,v$ 消失，反力只消去自由加速度在禁行方向的分量。若 $D$ 随位置或角度改变，即使 $G=0$，维持零横向速度也可能需要非零加速度。

## 11.2　哪种速度条件不能积成位置条件

**命题 11.2。** 若一个邻域内的约束分布可写成 $\ker D=\ker d f$，其中 $f$ 是满秩的局部位置约束组，那么任意两个处处许可的光滑向量场 $X,Y$ 的 Lie 括号仍处处许可。

**证明。** 对每个分量 $f_i$，有 $Xf_i=Yf_i=0$，所以 $[X,Y]f_i=X(Yf_i)-Y(Xf_i)=0$。只需找到一个不许可的括号就能排除这种写法；本章不需要证明逆方向。$\square$

对平面滑刀，以 $(x,y)$ 表示接触点、$\theta$ 表示朝向，设
$$
e(\theta)=(\cos\theta,\sin\theta),\qquad e_\perp(\theta)=(-\sin\theta,\cos\theta).
$$
约束 $e_\perp(\theta)\cdot(\dot x,\dot y)=0$ 允许沿 $e$ 平移及原地转动。相应向量场为 $X=\cos\theta\,\partial_x+\sin\theta\,\partial_y$ 与 $Y=\partial_\theta$，而 $[Y,X]=-\sin\theta\,\partial_x+\cos\theta\,\partial_y$ 恰指向不允许的横向。因而这不是一个可以由局部位置条件消去的约束；本章称这种情形为非完整约束。这里检验的是分布，不能仅凭 $D$ 里出现变量就下判断。

## 11.3　质心正好在接触点时

令质心与接触点重合，平移动能为 $m(\dot x^2+\dot y^2)/2$，转动动能为 $J\dot\theta^2/2$，$m,J>0$，无势力。沿许可速度写 $(\dot x,\dot y)=u e(\theta)$，$\omega=\dot\theta$。反力沿 $e_\perp$，且对 $\theta$ 的广义分量为零。对平动速度求导得
$$
m\frac d{dt}(u e)=m\dot u\,e+mu\omega e_\perp=\lambda e_\perp,
\qquad J\dot\omega=0.
$$
因此 $u,\omega$ 分别恒定，而反力 $\lambda=mu\omega$ 仍可能非零。若 $\omega\ne0$ 且 $u\ne0$，接触点走圆，半径为 $|u/\omega|$；若 $\omega=0$，路径为直线或静止。下一章把质心沿刀的朝向移离接触点，反力便同时改变角速度。

## 11.4　习题

<div data-mb-exercise="ch11-ex01">

**1.** 平面质点的动能是 $m|\dot q|^2/2$，势能为 $ky^2/2$，约束 $\dot y=0$。求反力与可行解，并解释势能是否改变。

</div>

<div data-mb-exercise="ch11-ex02">

**2.** 对单位质量、无势能平面质点，令约束为 $\dot y-y\dot x=0$。计算乘子，并给出能把该速度条件积分出来的一个位置函数。为什么这不是滑刀那种非完整情形？

</div>

<div data-mb-exercise="ch11-ex03">

**3.** 平面上同质量坐标 $x,y$ 受约束 $\dot x+\dot y=0$，外力是 $(F,0)$。计算约束反力、实际加速度及反力功率。

</div>

<div data-mb-exercise="ch11-ex04">

**4.** 滑刀从 $(x,y,\theta)=(0,0,0)$ 出发，构造一条许可曲线到达 $(0,d,0)$，$d>0$。说明这为什么不意味着可以瞬时向侧面滑，也不意味着这些曲线都是无外力解。

</div>

<div data-mb-exercise="ch11-ex05">

**5.** 在第 11.3 节的滑刀模型中令 $x(0)=y(0)=\theta(0)=0,\ u=2,\ \omega=-1$。求接触点轨迹及反力乘子，核对圆心和半径。

</div>

[查看本章题解](SOLUTIONS.md#第十一章)
