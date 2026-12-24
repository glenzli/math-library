# 第八十三章 原对偶混合梯度的度量近端点与间隙界

近端梯度法适合将目标拆成光滑部分与可高效近端求解的部分，但许多模型还包含线性映射后再作用的非光滑正则项，其复合近端映射未必容易计算。原对偶方法用共轭函数引入对偶变量，使两个非光滑部分可以各自取近端映射。本章建立一种原变量先更新的原对偶混合梯度格式，将其解释为某个正定度量下的近端点一步，由同一个三点不等式证明鞍点收敛和平均原对偶间隙的速率。关键在于线性耦合决定了步长条件和度量中的交叉项，不能将其当作两个独立近端算法。

## 83.1 鞍点模型和更新

设有限维欧氏空间 $X,Y$，$K:X\to Y$ 为线性映射。设 $g:X\to(-\infty,\infty]$、$h:Y\to(-\infty,\infty]$ 为真、下半连续凸函数，$h^*$ 为 Fenchel 共轭。考虑鞍函数

$$
\mathcal L(x,y)=g(x)+\langle Kx,y\rangle-h^*(y).
$$

只在比较点及实际变量各自属于对应函数的定义域时使用此有限值表达式。原问题为 $\min_x g(x)+h(Kx)$（由双共轭），对偶问题为 $\max_y -g^*(-K^*y)-h^*(y)$。我们假设存在鞍点 $(x_*,y_*)$，即

$$
-K^*y_*\in\partial g(x_*),\qquad Kx_*\in\partial h^*(y_*).
$$

这些条件与鞍点不等式等价，由凸次梯度的全局支持式直接得到。它们是本章的存在性假设，而非声称每个真闭凸问题都有鞍点。

给定步长 $\tau,\sigma>0$，定义迭代

$$
\begin{aligned}
x^{k+1}&=\operatorname{prox}_{\tau g}(x^k-\tau K^*y^k),\\
y^{k+1}&=\operatorname{prox}_{\sigma h^*}(y^k+\sigma K(2x^{k+1}-x^k)).
\end{aligned}
$$

每步只有 $g$ 和 $h^*$ 的独立近端计算以及 $K,K^*$ 的应用；不要求计算 $h\circ K$ 的近端。这里原变量先更新，而第二步用外推的原变量。若改成其他更新顺序，对应的度量交叉项也会改变，不能直接套用以下公式。

## 83.2 度量近端点结构

记 $u=(x,y)$，定义多值算子

$$
\mathcal A(u)=
\begin{pmatrix}\partial g(x)+K^*y\\\partial h^*(y)-Kx\end{pmatrix}.
$$

由次梯度单调性、线性耦合的两个交叉项抵消，$\mathcal A$ 单调。鞍点恰为其零点。引入对称线性度量矩阵

$$
M=\begin{pmatrix}\tau^{-1}I&-K^*\\-K&\sigma^{-1}I\end{pmatrix}.
$$

若 $\tau\sigma\|K\|^2<1$，则 $M$ 正定：令 $a=\|x\|/\sqrt\tau$，$b=\|y\|/\sqrt\sigma$，$q=\sqrt{\tau\sigma}\|K\|<1$，有

$$
(1-q)(a^2+b^2)\le\langle Mu,u\rangle
=\tau^{-1}\|x\|^2+\sigma^{-1}\|y\|^2-2\langle Kx,y\rangle
\le(1+q)(a^2+b^2).
$$

从近端最优性，

$$
\frac{x^k-x^{k+1}}\tau-K^*y^k\in\partial g(x^{k+1}),\quad
\frac{y^k-y^{k+1}}\sigma+K(2x^{k+1}-x^k)\in\partial h^*(y^{k+1}).
$$

加上相应的鞍点线性项，恰好得到

$$
M(u^k-u^{k+1})\in\mathcal A(u^{k+1}).
$$

因此这是度量 $M$ 下的近端点更新；它虽然逐分量计算，却具有一个整体的单调算子结构。反向从这个包含的两个分量也恰好恢复原更新式。

## 83.3 单调距离与迭代收敛

若 $u_*$ 为零点，由单调性，

$$
\langle M(u^k-u^{k+1}),u^{k+1}-u_*\rangle\ge0.
$$

定义 $\|v\|_M^2=\langle Mv,v\rangle$。用内积三点恒等式，

$$
\|u^{k+1}-u_*\|_M^2+\|u^{k+1}-u^k\|_M^2
\le\|u^k-u_*\|_M^2.
$$

因此迭代有界，连续步差平方可求和，故 $u^{k+1}-u^k\to0$。在有限维中取收敛子列 $u^{k_j+1}\to\bar u$，则 $M(u^{k_j}-u^{k_j+1})\to0$。由于真闭凸函数的次梯度图在有限维范数拓扑中闭（由 Fenchel 等号及下半连续性可证明），$\mathcal A$ 的图也闭，故 $0\in\mathcal A(\bar u)$。因此 $\bar u$ 是鞍点。再将距离单调式中的 $u_*$ 换成 $\bar u$，距离沿收敛子列趋零且非增，故整个序列 $u^k\to\bar u$。不必预设鞍点唯一。

## 83.4 原对偶间隙的平均证书

取任意比较对 $(x,y)\in\operatorname{dom}g\times\operatorname{dom}h^*$。选择 $a_x\in\partial g(x^{k+1})$ 和 $a_y\in\partial h^*(y^{k+1})$，使

$$
(a_x+K^*y^{k+1},a_y-Kx^{k+1})=M(u^k-u^{k+1}).
$$

两条次梯度支持不等式给

$$
\begin{aligned}
\mathcal L(x^{k+1},y)-\mathcal L(x,y^{k+1})
&\le \langle M(u^k-u^{k+1}),u^{k+1}-(x,y)\rangle\\
&=\tfrac12\|u^k-(x,y)\|_M^2-\tfrac12\|u^{k+1}-(x,y)\|_M^2
-\tfrac12\|u^k-u^{k+1}\|_M^2.
\end{aligned}
$$

积累并取平均，令 $\bar x_N=N^{-1}\sum_{k=1}^Nx^k$、$\bar y_N=N^{-1}\sum_{k=1}^Ny^k$。由鞍函数对 $x$ 凸、对 $y$ 凹，

$$
\boxed{\mathcal L(\bar x_N,y)-\mathcal L(x,\bar y_N)
\le\frac{\|u^0-(x,y)\|_M^2}{2N}.}
$$

因此若给定非空有界比较集 $C\subset\operatorname{dom}g$、$D\subset\operatorname{dom}h^*$，平均点的受限原对偶间隙

$$
G_{C,D}(\bar x_N,\bar y_N)=
\sup_{y\in D}\mathcal L(\bar x_N,y)-\inf_{x\in C}\mathcal L(x,\bar y_N)
$$

不超过 $\sup_{x\in C,y\in D}\|u^0-(x,y)\|_M^2/(2N)$。若比较集包含某个鞍点，则间隙非负；否则受限间隙未必非负。这就是 $O(N^{-1})$ 的平均证书。若对整个无界空间取上下确界，距离上界往往为无穷；不能直接由该式宣称全原始目标和全对偶目标的间隙都有相同速率。特殊模型若拥有有界的最优比较变量或额外强制性条件，可进一步得到实际目标证书。

## 83.5 习题

<div data-mb-exercise="ch83-ex01">

严格证明 $\mathcal A$ 的单调性，核对两个线性耦合项如何相互抵消。

</div>

<div data-mb-exercise="ch83-ex02">

证明当 $\tau\sigma\|K\|^2<1$ 时 $M$ 为正定，并在标量 $K=k\ne0$ 的情形确定何时为正定、半正定或不定。

</div>

<div data-mb-exercise="ch83-ex03">

逐分量从两条近端最优性推出度量近端点包含，并证明反向能够完全恢复原来的两步迭代。

</div>

<div data-mb-exercise="ch83-ex04">

从闭图性质和度量距离非增性证明全序列收敛；说明为什么只证明步差趋于零还不能得出这一结论。

</div>

<div data-mb-exercise="ch83-ex05">

取标量问题 $g(x)=x^2/2$、$h^*(y)=y^2/2$、$K=1$、$\tau=\sigma=1/2$，$u^0=(1,0)$。计算第一次原对偶步及其相对零鞍点的 $M$-距离平方，验证距离不等式。

</div>

[本章习题解答](SOLUTIONS.md#第八十三章)
