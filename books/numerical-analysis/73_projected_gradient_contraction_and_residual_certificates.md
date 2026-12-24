# 第七十三章　投影梯度的全局收缩与后验残差证书

前两章讨论了约束最小点的对偶与局部 KKT 认证。若可行域是闭凸集，目标函数具有统一的正 Hessian 下界，则还能构造一个具有全局收缩率的廉价迭代：先沿梯度移动，再投影回可行域。本章给出收敛性、步长选择、后验距离和目标误差证书。这里的假设比一般非线性约束问题强，但对应的结论可以直接用于大量凸数值优化模型。

## 73.1 欧氏投影和最优点固定方程

设非空闭凸集 $C\subset\mathbb R^n$。对任意 $z\in\mathbb R^n$，欧氏投影 $P_C(z)$ 是唯一最小化 $\|y-z\|^2$ 于 $y\in C$ 的点：连续目标的有界子水平集与闭性保证存在，平方距离严格凸给出唯一性。它具有变分刻画

$$
p=P_C(z)\quad\Longleftrightarrow\quad
p\in C,\quad \langle z-p,y-p\rangle\le0\quad(y\in C).
$$

必要性由沿 $p+t(y-p)$ 的单向导数得到；充分性则展开 $\|y-z\|^2=\|p-z\|^2+\|y-p\|^2+2\langle p-z,y-p\rangle$。对 $p=P_C(z),q=P_C(w)$，将 $y=q$ 及 $y=p$ 分别代入两不等式并相加可得

$$
\|p-q\|^2\le\langle p-q,z-w\rangle,
\qquad\|P_C(z)-P_C(w)\|\le\|z-w\|.
$$

设 $f$ 为 $\mathbb R^n$ 上的二次连续可微函数，且在 $C$ 上满足统一 Hessian 条件

$$
0<mI\preceq\nabla^2f(x)\preceq LI,\qquad 0<m\le L.
$$

在可行线段内积分 Hessian 得

$$
f(y)\ge f(x)+\langle\nabla f(x),y-x\rangle+\frac m2\|y-x\|^2.
$$

取固定 $x\in C$，该式给出沿无界可行点的强制增长，故最小值存在。严格凸性保证最小点 $x_*$ 唯一。由一阶变分与上述强凸性不等式，

$$
x_*\text{ 最优}\quad\Longleftrightarrow\quad
\langle\nabla f(x_*),y-x_*\rangle\ge0\quad(y\in C).
$$

因此对任意步长 $\tau>0$，最优点等价于固定点

$$
x_*=T_\tau(x_*),\qquad T_\tau(x)=P_C(x-\tau\nabla f(x)).
$$

约束最优点的梯度一般不为零，所以不应直接用 $\|\nabla f(x)\|$ 当作统一的停止残差。

## 73.2 收缩率与最优步长界

对 $x,y\in C$，令

$$
H_{xy}=\int_0^1\nabla^2 f(y+t(x-y))dt .
$$

它实对称且 $mI\preceq H_{xy}\preceq LI$，并满足 $\nabla f(x)-\nabla f(y)=H_{xy}(x-y)$。故

$$
\|(x-\tau\nabla f(x))-(y-\tau\nabla f(y))\|
\le q_\tau\|x-y\|,
\quad
q_\tau=\max\{|1-\tau m|,|1-\tau L|\}.
$$

这是因为对称矩阵 $I-\tau H_{xy}$ 的特征值都在两个端点之间，其算子范数不超过两端绝对值中的较大者。再由投影非扩张，$T_\tau$ 至少具有相同的收缩常数。若 $0<\tau<2/L$，则 $0\le q_\tau<1$。于是从任意 $x_0\in C$ 出发的迭代

$$
x_{k+1}=T_\tau(x_k)
$$

满足 $\|x_k-x_*\|\le q_\tau^k\|x_0-x_*\|$，并始终可行。若 $q_\tau=0$，第一次迭代即返回最优点。

在仅已知 $[m,L]$ 特征值范围时，最小化上述收缩常数得到

$$
\tau_{\rm opt}=\frac{2}{m+L},\qquad q_{\rm opt}=\frac{L-m}{L+m}.
$$

验证：若 $\tau\le\tau_{\rm opt}$，则 $q_\tau\ge1-\tau m\ge1-\tau_{\rm opt}m=q_{\rm opt}$；若 $\tau\ge\tau_{\rm opt}$，则 $q_\tau\ge\tau L-1\ge\tau_{\rm opt}L-1=q_{\rm opt}$。在指定步长处两个端点绝对值相等，达到该下界。这优化的是统一收缩界而不是每一个特定函数和投影的实际最佳步长。

## 73.3 距离的后验停止条件

定义投影梯度残差

$$
R_\tau(x)=\frac{x-T_\tau(x)}{\tau}.
$$

令 $y=T_\tau(x)$。用固定点关系及收缩性，

$$
\|x-x_*\|\le\|x-y\|+\|y-x_*\|
\le\tau\|R_\tau(x)\|+q_\tau\|x-x_*\|.
$$

反方向也有 $\|x-y\|\le(1+q_\tau)\|x-x_*\|$。因此

$$
\boxed{
\frac{\tau\|R_\tau(x)\|}{1+q_\tau}
\le\|x-x_*\|\le
\frac{\tau\|R_\tau(x)\|}{1-q_\tau}.}
$$

记录右端即可获得严格的后验距离界。若选 $\tau=2/(m+L)$，有 $\tau/(1-q_\tau)=1/m$，于是 $\|x-x_*\|\le\|R_\tau(x)\|/m$。注意这不同于迭代次数的先验界，计算时不用知道初始点距最优点多远。

## 73.4 目标误差证书

由投影变分式在 $y=T_\tau(x)$ 处定义法向量

$$
n_y=\frac{x-y}{\tau}-\nabla f(x)
\in N_C(y)=\{n:\langle n,v-y\rangle\le0,\ v\in C\}.
$$

令 $r_y=\nabla f(y)+n_y$，则

$$
r_y=(\tau^{-1}I-H_{xy})(x-y),\qquad
\|r_y\|\le q_\tau\|R_\tau(x)\|.
$$

由强凸性，对任意 $v\in C$，

$$
f(v)\ge f(y)+\langle r_y,v-y\rangle+\frac m2\|v-y\|^2.
$$

这是因为加入法向量的内积只会减小右侧。进一步对全空间向量 $v-y$ 完成平方，得到右侧不小于 $f(y)-\|r_y\|^2/(2m)$。取 $v=x_*$ 便得

$$
0\le f(y)-f(x_*)\le \frac{q_\tau^2}{2m}\|R_\tau(x)\|^2.
$$

这里上界针对**投影更新后的可行点** $y$，不能仅由同样论证写成对原点 $x$ 的相同估计。还可用投影变分式取 $v=x$ 得 $\langle \nabla f(x),y-x\rangle\le-\|y-x\|^2/\tau$，结合 Hessian 上界的 Taylor 不等式，证明

$$
f(y)\le f(x)-\left(\frac1\tau-\frac L2\right)\|y-x\|^2.
$$

所以允许的收缩步长同时保证目标不增。

## 73.5 习题

<div data-mb-exercise="ch73-ex01">

证明闭凸集的投影存在唯一、变分刻画及非扩张性，再证明强凸约束最小点恰是投影梯度固定点。

</div>

<div data-mb-exercise="ch73-ex02">

用线段 Hessian 平均证明投影梯度的全局收缩率，并推导使统一收缩界最小的步长。

</div>

<div data-mb-exercise="ch73-ex03">

由收缩性质推导后验距离上下界，并说明使用最优统一步长时的上界。

</div>

<div data-mb-exercise="ch73-ex04">

构造更新点的法向量与一阶残差，以完成平方证明目标误差证书；另利用投影式推导目标下降量。

</div>

<div data-mb-exercise="ch73-ex05">

设 $C=[0,1]^2$、$f(x)=\tfrac12(x_1+1)^2+(x_2-\tfrac12)^2$，取 $x_0=(1,0)$。算出 $m,L,\tau_{\rm opt},q_{\rm opt}$、一次投影更新和实际目标差，验证后验距离及目标误差上界。

</div>

[本章习题解答](SOLUTIONS.md#第七十三章)
