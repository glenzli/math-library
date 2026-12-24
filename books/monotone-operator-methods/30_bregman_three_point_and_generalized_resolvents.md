# 第三十章　Bregman 距离的三点恒等式与广义预解映射

普通近端点方法使用平方距离惩罚，这相当于用同一种欧氏度量观察每一个位置。若凸函数在不同方向上的增长很不相同，或者变量自然携带了非均匀的尺度，同一平方距离未必是最有用的参照。可以改用另一个强凸函数在起点处的一阶线性化误差作为距离代价。这个代价一般不对称，也不满足三角不等式，却保留了近端迭代所需的一条精确三点恒等式。本章将说明如何用它代替 Hilbert 空间中平方范数的展开，从而得到广义预解映射及其收敛证明。

## 30.1 线性化误差和精确三点关系

在有限维实空间 $\mathbb R^d$ 上，设 $h:\mathbb R^d\to\mathbb R$ 连续可微，并相对于一个固定范数 $\|\cdot\|$ 为 $m$-强凸，其中 $m>0$：
$$
 h(u)\ge h(v)+\langle\nabla h(v),u-v\rangle+\frac m2\|u-v\|^2.
$$
这里配对 $\langle\cdot,\cdot\rangle$ 联系一个线性泛函和一个向量；对应对偶范数为 $\|\cdot\|_*$. 定义
$$
 D_h(u,v)=h(u)-h(v)-\langle\nabla h(v),u-v\rangle.
$$
于是 $D_h(u,v)\ge(m/2)\|u-v\|^2$。特别地，它非负且仅在 $u=v$ 时为零。若 $h(u)=\tfrac12u^TMu$，其中 $M$ 对称正定，则 $D_h(u,v)=\tfrac12(u-v)^TM(u-v)$；这时它恰是固定加权平方范数的一半。若 $h$ 不是二次函数，通常不能交换两个变量。

**引理 30.1（三点恒等式）**　任意三个点 $x,y,z$ 满足
$$
 D_h(z,x)-D_h(z,y)-D_h(y,x)
 =\langle\nabla h(y)-\nabla h(x),z-y\rangle.
$$
相应的对称和满足
$$
 D_h(x,y)+D_h(y,x)
 =\langle\nabla h(x)-\nabla h(y),x-y\rangle.
$$

**证明。** 将三个 $D_h$ 的定义代入左侧，函数值全部抵消。只保留梯度配对，两项以 $z-y$ 为共同因子，便得到第一式。第二式取 $z=x$ 或直接把两个距离相加即可。证毕。

第一式既不是三角不等式，也没有统一的正负号；符号由两个梯度的差与第三个点的相对位置共同决定。后续单调性正是用来控制右端的。

另一个实用事实是：若 $h$ 在连接 $x,y$ 的线段邻域二次连续可微，则沿线段的一元积分余项给出
$$
 D_h(y,x)=\int_0^1(1-t)(y-x)^T
       \nabla^2h(x+t(y-x))(y-x)\,dt .
$$
这说明当 Hessian 随位置改变时，距离具体测量的是沿线段积累的曲率；交换两个端点相当于改变积分中曲率的权重。

## 30.2 广义预解问题及其唯一性

设 $A:\mathbb R^d\rightrightarrows\mathbb R^d$ 是单调关系，即对任何 $(y,a),(v,b)$ 属于其图，有 $\langle a-b,y-v\rangle\ge0$。给定 $\gamma>0$，考虑关系
$$
 \nabla h(x)-\nabla h(y)\in\gamma A(y).
$$
若此式对给定 $x$ 有解，则记解为 $J^h_{\gamma A}(x)$。不先假定任意单调关系的求解问题都处处有解；这一点需要另外的存在性条件。

**命题 30.2（广义坚定性和单值性）**　若 $y=J^h_{\gamma A}(x)$、$v=J^h_{\gamma A}(w)$ 都存在，则
$$
 \begin{aligned}
 &D_h(y,v)+D_h(v,y)\\
 &\qquad\le\langle\nabla h(x)-\nabla h(w),y-v\rangle.
 \end{aligned}
$$
因此给定输入的解至多一个。若 $h$ 的梯度在所考察的点之间具有对偶范数 Lipschitz 常数 $L$，则 $\|y-v\|\le (L/m)\|x-w\|$。

**证明。** 由预解方程，$\gamma^{-1}(\nabla h(x)-\nabla h(y))$ 与 $\gamma^{-1}(\nabla h(w)-\nabla h(v))$ 分别属于 $A(y),A(v)$。把它们代入单调性，整理得
$$
 \langle\nabla h(y)-\nabla h(v),y-v\rangle
 \le\langle\nabla h(x)-\nabla h(w),y-v\rangle.
$$
左边由引理 30.1 恰为对称和，证得第一式。左侧至少为 $m\|y-v\|^2$，若 $x=w$ 便迫使 $y=v$。若输入不同，利用对偶范数不等式及梯度的 Lipschitz 界，再在 $y\ne v$ 时约去 $\|y-v\|$，得所求估计。证毕。

对于 $A=\partial f$，其中 $f$ 为闭真凸函数（允许取 $+\infty$，不恒为 $+\infty$），广义预解有一个完整的变分解释。

**定理 30.3（Bregman 近端点的存在与等价式）**　任意 $x$ 和 $\gamma>0$，问题
$$
 y=\mathop{\arg\min}_{u\in\mathbb R^d}
       \{\gamma f(u)+D_h(u,x)\}
$$
存在唯一解，而且该解恰满足广义预解方程，$A=\partial f$。

**证明。** 有限维闭真凸函数存在一个全局仿射下界，这是凸分离定理对其上图的直接推论。故 $\gamma f(u)+D_h(u,x)$ 大于等于某个仿射函数加 $\tfrac m2\|u-x\|^2$，从而其有限子水平集有界。目标函数下半连续且至少在一点有限，因此其下确界可由紧子水平集里的点取得。严格凸性保证极小点唯一。可微凸函数 $h$ 与闭真凸函数的次微分和式在这里适用，因为 $h$ 处处有限且连续。最优性 $0\in\gamma\partial f(y)+\nabla h(y)-\nabla h(x)$，恰等价于所需预解方程。证毕。

## 30.3 对零点的单步和全程距离下降

设单调关系 $A$ 存在零点 $z$，即 $0\in A(z)$。对于有定义的一步 $y=J^h_{\gamma A}(x)$，由单调性，
$$
 \langle\nabla h(x)-\nabla h(y),y-z\rangle\ge0.
$$

**命题 30.4（Bregman Fejér 下降）**　对每个零点 $z$，
$$
 D_h(z,y)+D_h(y,x)\le D_h(z,x).
$$

**证明。** 引理 30.1 的右侧等于 $\langle\nabla h(x)-\nabla h(y),y-z\rangle$，由上述单调性非负。将三点恒等式移项即得。证毕。

**定理 30.5（有限维广义近端迭代收敛）**　设 $A$ 单调且图闭，有非空零点集。假设迭代 $x_{k+1}=J^h_{\gamma_k A}(x_k)$ 每步有定义，且 $\inf_k\gamma_k>0$。则 $x_k$ 收敛至某个零点。

**证明。** 任取零点 $z$，累加命题 30.4 的不等式，得到
$$
 D_h(z,x_N)+\sum_{k=0}^{N-1}D_h(x_{k+1},x_k)
 \le D_h(z,x_0).
$$
强凸性给出序列有界以及 $\sum_k\|x_{k+1}-x_k\|^2<\infty$，所以步差趋于零。有限维空间中连续梯度在包含整个有界序列的紧球上一致连续，因此
$$
 a_{k+1}=\frac{\nabla h(x_k)-\nabla h(x_{k+1})}{\gamma_k}
 \longrightarrow0 .
$$
每个 $(x_{k+1},a_{k+1})$ 属于 $A$ 的图。取收敛子列 $x_{k_i}\to z_*$；因步差趋于零，$x_{k_i+1}\to z_*$。图的闭性推出 $0\in A(z_*)$。再以这个零点作为参照，由命题 30.4，$D_h(z_*,x_k)$ 非增；沿上述子列它由连续性趋于零，故全列趋于零。强凸下界说明 $\|x_k-z_*\|\to0$。证毕。

例如取定理 30.3 的闭真凸函数且存在极小点，次微分的图闭，故上述条件全部满足。这是在有限维和全空间可微强凸参照函数的明确范围内的结论。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1** 对 $h(t)=t^2/2+t^4/4$，求 $D_h(1,0)$ 与 $D_h(0,1)$。说明距离一般不对称。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2** 对上题的 $h$，取 $x=0,y=1,z=2$，直接核对三点恒等式。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3** 取 $h(u)=u^TMu/2$，$f(u)=u^TBu/2$，其中 $M$ 对称正定、$B$ 对称半正定。求 Bregman 近端映射的矩阵公式。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4** 若参照函数相对于给定范数为二-强凸，梯度的 Lipschitz 常数为五，用命题 30.2 求解映射的 Lipschitz 常数上界。说明这不必是非扩张映射。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5** 若迭代条件满足定理 30.5，$m=2$ 且 $D_h(z,x_0)=9$，求前 $N$ 步中最小步差范数的上界。

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
