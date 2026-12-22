# 第十章　从一刀分图到扩散谱隙

把两张内部连得很紧的图用一条细边接起来。一侧若先热、另一侧先冷，各自内部很快均匀，两边之间却需要很久才接近。同一条细边若只接着两个顶点，每次过界就影响整侧；若两侧原有很多粗边，同样的过界电导只能改变很小一部分温度。要量化这种慢，不能光数过界的边，还须把过界权除以一侧的总度。本章比较这样测出的瓶颈与归一化扩散的谱隙，再说明怎样从一份特征函数反过来找割。

## 10.1 让顶点按它的总度计热容量

设 $G$ 有限、连通、无自环，至少有两个顶点，无向边权 $w_{xy}>0$。令 $d_x=\sum_y w_{xy}$，$D=\operatorname{diag}(d_x)$，$L$ 为原图拉普拉斯。用 $d_x$ 作热容量，对应算子为
$$
\mathcal L=D^{-1}L=I-P,\qquad P(x,y)=w_{xy}/d_x.
$$
它在带权内积 $\langle f,g\rangle_d=\sum_x d_x f(x)g(x)$ 下是自伴的，能量为
$$
\mathcal E(f)=\langle f,\mathcal Lf\rangle_d
=\sum_{\{x,y\}\in E} w_{xy}\bigl(f(x)-f(y)\bigr)^2.
$$
这里边只数一次。图连通，所以零空间正是常数。记 $\lambda_2>0$ 为最小的非零特征值；由自伴矩阵的谱分解，
$$
\lambda_2=\min_{\langle f,1\rangle_d=0,\ f\ne0}\frac{\mathcal E(f)}{\|f\|_d^2}.
$$
等价地，可以用对称矩阵 $D^{-1/2}LD^{-1/2}$ 计算本章谱值。把全部边权同时乘一个正数，$D^{-1}L$ 不变；若热容量全取 $1$，算子是 $L$，此时没有这种不变性。

对顶点集 $S$，记 $\operatorname{vol}(S)=\sum_{x\in S}d_x$，$\partial_w S=\sum_{x\in S,\ y\notin S}w_{xy}$。记 $M=\operatorname{vol}(V)$。定义**割的导通率**
$$
h=\min_{0<\operatorname{vol}(S)\le M/2}
  \frac{\partial_w S}{\operatorname{vol}(S)} .
$$
只取较小侧或恰好一半，避免把一个几乎占全图的集合误当成好割。对任一给定的两侧割，等价的分母是两侧总度中的较小者。

## 10.2 谱隙夹在两条割界之间

**定理 10.1（归一化 Cheeger 不等式）。** 有
$$
\frac{h^2}{2}\le\lambda_2\le 2h.
$$

**证明（上界）。** 对满足体积限制的集合 $S$，令 $s=\operatorname{vol}(S)$，用 $f=\mathbf 1_S-s/M$ 作测试函数。它的加权均值为零，且 $\mathcal E(f)=\partial_w S$、$\|f\|_d^2=s(M-s)/M$。于是
$$
\lambda_2\le\frac{\partial_w S}{s}\frac{M}{M-s}
\le2\,\frac{\partial_w S}{s}.
$$
取使后一个比值最小的 $S$。

**证明（下界）。** 取一个均值为零的 $\lambda_2$ 特征函数 $f$。它有正值也有负值，正、负支撑不交，所以至少有一侧的体积不超过 $M/2$。必要时把 $f$ 换为 $-f$，并取 $g=f_+=\max(f,0)$，使 $g$ 的非零支撑是这一小侧。对任意一条边，正部函数保序且是 $1$-Lipschitz，故
$$
(g(x)-g(y))^2\le(g(x)-g(y))(f(x)-f(y)).
$$
乘边权相加、把两端的项合并，得到 $\mathcal E(g)\le \langle g,\mathcal L f\rangle_d=\lambda_2\|g\|_d^2$。截断后的 $g$ 不再是特征函数，这里用的是它与原函数的能量比较，而不是替它套用同一个特征方程。

令 $S_t=\{x:g(x)^2>t\}$。一条边在阈值 $t$ 穿过割，当且仅当 $t$ 落在两端平方值之间（至多差区间端点）。所以
$$
\sum_{\{x,y\}\in E}w_{xy}|g(x)^2-g(y)^2|
=\int_0^\infty\partial_w S_t\,dt
\ge h\int_0^\infty\operatorname{vol}(S_t)\,dt
=h\|g\|_d^2.
$$
因为每个 $S_t$ 都包含在 $g$ 的小体积支撑内，才可以用 $h$ 作这一步下界。空集同时贡献零。另一方面，柯西–施瓦茨不等式给
$$
\begin{aligned}
\sum_{\{x,y\}\in E}w_{xy}|g(x)^2-g(y)^2|
&\le \mathcal E(g)^{1/2}
  \left(\sum_{\{x,y\}\in E} w_{xy}(g(x)+g(y))^2\right)^{1/2}\\
&\le \sqrt{2\mathcal E(g)}\,\|g\|_d .
\end{aligned}
$$
最后一行使用 $(a+b)^2\le2(a^2+b^2)$，每个顶点的 $g(x)^2$ 按相邻边权加起来便是 $d_xg(x)^2$。除以非零的 $\|g\|_d^2$，得到 $h\le\sqrt{2\lambda_2}$，即所求下界。$\square$

**推论 10.2（扫过阈值能找出一个割）。** 将定理证明中的 $g(x)^2$ 从大到小排列，扫过不同的正值。至少有一个非空阈值集 $S_t$，满足 $\partial_w S_t/\operatorname{vol}(S_t)\le\sqrt{2\lambda_2}$。

**证明。** 比值 $\int \partial_w S_t\,dt/\int\operatorname{vol}(S_t)\,dt$ 是各非空阈值区间的导通率以「区间长度乘体积」为权的平均。柯西–施瓦茨及截断估计给这个平均的上界 $\sqrt{2\lambda_2}$。其中至少有一个比值不超过平均值。实际只须看平方值之间的有限多个区间，而无须检查每个实数阈值。$\square$

## 10.3 谱隙量的是哪一种慢

令 $\bar f_d=M^{-1}\sum_x d_xf(x)$。连续归一化扩散 $u(t)=e^{-t\mathcal L}f$ 满足
$$
\|u(t)-\bar f_d\|_d\le e^{-t\lambda_2}\|f-\bar f_d\|_d
$$
（公式把 $\bar f_d$ 视作常值函数）。理由是非恒定成分在一组加权正交特征向量上分别乘 $e^{-t\lambda_j}$，而最慢的 $\lambda_2$ 方向恰好达到这个界。

对于第五章的逐步游走，不应把 $P^k$ 的收敛直接从同一个不等式读出，因为 $P$ 可能有负特征值 $-1$。若改为每一步以一半概率原地停留，即用 $P_{\mathrm{lazy}}=(I+P)/2$，则在 $\mathcal L$ 的特征空间上乘 $1-\lambda_j/2$。所有 $\lambda_j\le2$，因为 $\mathcal E(f)\le2\|f\|_d^2$，所以这些乘子都非负。于是
$$
\|P_{\mathrm{lazy}}^k f-\bar f_d\|_d
\le(1-\lambda_2/2)^k\|f-\bar f_d\|_d
\quad(k\ge1).
$$
这一修改是在说清离散时间的周期性，不是另一个割的定义。

## 习题

<div data-mb-exercise="ch10-ex01">

**练习 10.1（一条边也能来回振荡）。** 两点只有一条电导为 $a>0$ 的边。求 $h,\lambda_2$ 及 $e^{-t\mathcal L}$ 在反对称方向上的乘子，并比较逐步游走与懒游走。解释为什么答案不随 $a$ 改变。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2（长链的割与慢热）。** 求单位权的 $n$ 点路径（$n\ge2$）的 $h$，按 $n$ 的奇偶分别给出。用线性温度 $f(i)=i-(n+1)/2$ 给一个谱隙上界，并对照 Cheeger 下界说明 $\lambda_2$ 的数量级。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3（两只三角形中间架一段细桥）。** 两个三角形各有三条单位权边，由一条权为 $\varepsilon\in(0,1]$ 的桥相连。求 $h$，并给 $\lambda_2$ 的上下界。为何不能仅从这两条界断定谱隙的精确阶？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4（阈值平均不等于逐点平均）。** 四点路径的三条边权依次为 $1,2,1$。令 $g=(2,1,0,0)$，列出非空阈值 $S_t=\{g^2>t\}$ 各自的体积、割权和区间长度。求阈值导通率的体积加权平均与其中最小值，并核对定理 10.1 所用的上界 $\sum w|g(x)^2-g(y)^2|\le\sqrt{2\mathcal E(g)}\|g\|_d$。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5（同一份初温，两种平衡）。** 单位权的三点路径从 $f=(0,1,0)$ 出发，分别求归一化热半群和单位热容量热半群的精确温度、极限；并求归一化懒游走作用一步后的 $f$。解释两个连续时间极限为何不同。

</div>

[查看本章题解](SOLUTIONS.md#第十章)
