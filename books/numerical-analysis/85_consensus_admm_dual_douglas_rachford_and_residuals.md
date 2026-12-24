# 第八十五章 一致性 ADMM、对偶 Douglas–Rachford 等价与残差

第84章通过两个反射近端映射的平均建立了 Douglas–Rachford 分裂（DRS）的固定点收敛。若两个函数分别适合不同计算模块，可将最小化复合和的问题写成一致性约束，从而得到交替方向乘子法（ADMM）。本章证明一致性约束情形恰为对偶空间的 DRS，并从固定点步差导出原始与对偶残差的具体关系。

## 85.1 一致性约束与交替更新

设 $f,g:\mathbb R^d\to(-\infty,+\infty]$ 为恰当下半连续凸函数。假设存在一对 $x_*,y_*$ 满足

$$
-y_*\in\partial f(x_*),\qquad y_*\in\partial g(x_*).
$$

这是问题 $\min_{x=z}\; f(x)+g(z)$ 的鞍点证书，最优值记为 $P_*=f(x_*)+g(x_*)$。取固定罚参数 $\rho>0$。增广 Lagrangian 为

$$
\mathcal L_\rho(x,z,y)=f(x)+g(z)+\langle y,x-z\rangle+\tfrac\rho2\|x-z\|^2.
$$

ADMM 的一步为

$$
\begin{aligned}
x^{k+1}&=\operatorname{prox}_{f/\rho}(z^k-y^k/\rho),\\
z^{k+1}&=\operatorname{prox}_{g/\rho}(x^{k+1}+y^k/\rho),\\
y^{k+1}&=y^k+\rho(x^{k+1}-z^{k+1}).
\end{aligned}
$$

这里 $\operatorname{prox}_{f/\rho}$ 表示最小化 $f(u)/\rho+\|u-v\|^2/2$ 的唯一点。两个近端子问题都在整个空间求解，但惩罚项推动两个变量最终相同。定义原始与对偶残差

$$
r^{k+1}=x^{k+1}-z^{k+1},\qquad
s^{k+1}=\rho(z^{k+1}-z^k).
$$

近端最优性直接给出

$$
-y^{k+1}-s^{k+1}\in\partial f(x^{k+1}),\qquad
y^{k+1}\in\partial g(z^{k+1}).
$$

所以不论初始 $y^0,z^0$ 如何，从第1步起二者总落在 $\partial g$ 的图上。

## 85.2 对偶分裂及等价迭代变量

Fenchel 共轭记为 $f^*(v)=\sup_x(\langle v,x\rangle-f(x))$。对任意 $y$，Fenchel 不等式给 $-f^*(-y)-g^*(y)\le P_*$；所假设鞍点使取 $y=y_*$ 时等号成立。定义对偶最小化函数

$$
G(y)=g^*(y),\qquad H(y)=f^*(-y).
$$

利用次梯度关系的共轭反演，$x_*\in\partial G(y_*)$、$-x_*\in\partial H(y_*)$，故满足第84章 DRS 的固定点存在条件。

令 $k\ge1$（若 $y^0\in\partial g(z^0)$，也可从 $k=0$ 开始），定义

$$
w^k=y^k+\rho z^k,\qquad
q^{k+1}=y^k+\rho(x^{k+1}-z^k).
$$

因 $z^k\in\partial G(y^k)$，近端关系给 $y^k=J_G(w^k)$，其中 $J_G=\operatorname{prox}_{\rho G}$。第一子步给 $-q^{k+1}\in\partial f(x^{k+1})$，故 $-x^{k+1}\in\partial H(q^{k+1})$。又

$$
2y^k-w^k=q^{k+1}-\rho x^{k+1},
$$

所以 $q^{k+1}=J_H(2y^k-w^k)$。最后的乘子更新可改写成

$$
w^{k+1}=y^{k+1}+\rho z^{k+1}
=y^k+\rho x^{k+1}=w^k+q^{k+1}-y^k.
$$

这恰是第84章以 $\rho$ 为近端步长的 DRS。特别 DRS 的固定点变量是 $w$，而非原乘子 $y$。

## 85.3 有限维收敛、分裂步差及可计算证书

第84章结论给 $w^k\to\bar w$ 为某 DRS 固定点，$y^k=J_G(w^k)\to\bar y$，且 $z^k=(w^k-y^k)/\rho\to\bar z$。又 $x^{k+1}=(w^{k+1}-y^k)/\rho\to\bar z$。固定点近端关系给 $\bar z\in\partial G(\bar y)$、$-\bar z\in\partial H(\bar y)$，即原问题鞍点证书。因此所有三组变量都收敛，且原始和对偶残差趋零。

对每个 $k\ge1$，有

$$
w^{k+1}-w^k=\rho r^{k+1}+s^{k+1}.
$$

同时 $\partial g$ 的单调性给 $\langle y^{k+1}-y^k,z^{k+1}-z^k\rangle\ge0$，也就是 $\langle r^{k+1},s^{k+1}\rangle\ge0$。所以

$$
\rho^2\|r^{k+1}\|^2+\|s^{k+1}\|^2\le\|w^{k+1}-w^k\|^2.
$$

若 $w_*=y_*+\rho x_*$ 为任一固定点，第84章 Fejér 不等式与步差单调性给

$$
\sum_{k=1}^N(\rho^2\|r^{k+1}\|^2+\|s^{k+1}\|^2)
\le\|w^1-w_*\|^2,\qquad
\rho^2\|r^{N+1}\|^2+\|s^{N+1}\|^2\le\frac{\|w^1-w_*\|^2}N .
$$

因此两个残差平方和可求和，最后一步有定量上界。但 $r$ 与 $s$ 各自不必单调。近端证书还表明若两者恰为零，则 $x^{k+1}=z^{k+1}$ 对应全局最优；只知非零残差小则仍需额外信息才能估计目标误差。

## 85.4 一维二次函数的罚参数作用

令 $f(x)=a x^2/2$、$g(x)=b x^2/2$，$a,b>0$。在 $k\ge1$ 时 $y^k=b z^k$，所以

$$
x^{k+1}=\frac{\rho-b}{a+\rho}z^k,\qquad
z^{k+1}=\frac{\rho^2+ab}{(a+\rho)(b+\rho)}z^k.
$$

此收缩因子严格介于零与一，也等于 $w$ 的线性收缩因子。其导数为

$$
\frac{d}{d\rho}
\frac{\rho^2+ab}{(a+\rho)(b+\rho)}
=\frac{(a+b)(\rho^2-ab)}{[(a+\rho)(b+\rho)]^2}.
$$

所以此特例最优罚参数为 $\rho=\sqrt{ab}$；一般非二次、多维或不同约束下无须沿用该最优值。

## 习题

<div data-mb-exercise="ch85-ex01">

从交替近端更新直接推导两个次梯度残差证书，说明为什么任意初始条件只在第一步之后保证 $\partial g$ 的图关系。

</div>
<div data-mb-exercise="ch85-ex02">

设 $x^1,z^1,y^1$ 得自一次 ADMM 更新。证明在 $w^1=y^1+\rho z^1$ 启动 DRS，能严格重构后续 ADMM 的 $y,z,x$，并写出重构公式。

</div>
<div data-mb-exercise="ch85-ex03">

给出固定点 $w_*$ 对应的原变量鞍点；反过来从任一原鞍点构造固定点。证明此对应双射。

</div>
<div data-mb-exercise="ch85-ex04">

设 $f(x)=x^2/2$、$g(x)=9x^2/2$，分别求罚参数 $\rho=1,3,9$ 时的线性收缩因子，并验证最优参数选择。

</div>
<div data-mb-exercise="ch85-ex05">

令 $f=I_A,g=I_B$ 为非空闭仿射子空间的指标函数，假设 $A\cap B\ne\varnothing$。写出 ADMM 两个近端子步并证明 $r^{k+1}=s^{k+1}=0$ 时由输出得到公共点。这里无需假设两个子空间的交点唯一。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
