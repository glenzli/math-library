# 第一百零八章 自适应三次正则化的一阶及二阶驻点复杂度

上一章的三次模型全局证书可同时处理梯度下降和负曲率。本章将其用于真实函数，证明在 Hessian Lipschitz 条件下，每个被接受的大步都有三次量级的真实下降，且新的梯度残差由步长平方控制、负曲率残差由步长控制。这三种幂次关系共同给出一阶及二阶驻点的明确外层次数界。随后说明无需预先知道 Hessian Lipschitz 常数的简单自适应验收规则。

## 108.1 Hessian Lipschitz 给 Taylor 余量

设 $f:\mathbb R^d\to\mathbb R$ 二次连续可微且 $f_{\inf}>-\infty$，其 Hessian 在全空间满足
$$
\|\nabla^2f(x)-\nabla^2f(y)\|\le L\|x-y\|,\quad L>0.
$$
固定当前点 $x$，记 $g=\nabla f(x),B=\nabla^2f(x)$。沿线积分给两个余量：
$$
\begin{aligned}
\|\nabla f(x+p)-g-Bp\|
&\le\int_0^1 Lt\|p\|^2dt=\tfrac L2\|p\|^2,\\
|f(x+p)-f(x)-g^Tp-\tfrac12p^TBp|
&\le \tfrac L6\|p\|^3.
\end{aligned}
$$
第二式可由第一式对 $tp$ 再积分（余量界乘 $\|p\|$，$\int_0^1 t^2dt=1/3$）。因此若 $\sigma\ge L/2$，第107章三次模型
$$
m_\sigma(p)=g^Tp+\tfrac12p^TBp+\tfrac{\sigma}{3}\|p\|^3
$$
为真实目标增量的全局上界，精确模型最小步必令真实目标不增加。

## 108.2 新点的两类驻点证书

若 $p$ 为精确三次全局最优步，令 $r=\|p\|$。由上一章全局证书，
$$
g+Bp=-\sigma r p,\quad B+\sigma rI\succeq0,\quad
D=-m_\sigma(p)\ge\sigma r^3/6.
$$
由梯度余量，在新点 $x^+=x+p$，
$$
\|\nabla f(x^+)\|\le(\sigma+L/2)r^2 .
$$
由半正定关系和 Hessian Lipschitz，对任一单位向量 $v$ 有
$$
v^T\nabla^2f(x^+)v\ge v^TBv-Lr\ge-(\sigma+L)r,
$$
故 $\lambda_{\min}(\nabla^2f(x^+))\ge-(\sigma+L)r$。因此小步长同时保证新点的梯度小和 Hessian 无大的负特征值。若 $r=0$，全局证书直接给 $g=0,B\succeq0$，当前点已满足二阶必要驻点条件，可停止。

给定 $\varepsilon_g,\varepsilon_H>0$，称点满足二阶容差若
$$
\|\nabla f(x)\|\le\varepsilon_g,\qquad
\lambda_{\min}(\nabla^2f(x))\ge-\varepsilon_H .
$$
若新点不满足，则至少一项证书失败，即步长严格大于 $\sqrt{\varepsilon_g/(\sigma+L/2)}$ 或大于 $\varepsilon_H/(\sigma+L)$。统一写为
$$
r>\min\left(\sqrt{\frac{\varepsilon_g}{\sigma+L/2}},\frac{\varepsilon_H}{\sigma+L}\right).
$$
这不是反向充要条件：较大步也可能恰好到达驻点，因此以下只用不达标推出步长下界。

## 108.3 固定参数的外层复杂度与极限

首先假设固定 $\sigma\ge L/2$。由第一节的模型上界及预测下降，
$$
f(x_k)-f(x_{k+1})\ge D_k\ge\frac{\sigma}{6}\|p_k\|^3 .
$$
目标总下降至多 $F=f(x_0)-f_{\inf}$，因此
$$
\sum_{k\ge0}\|p_k\|^3\le6F/\sigma.
$$
若无限迭代，则 $\|p_k\|\to0$。上一节的新点证书遂给
$$
\|\nabla f(x_k)\|\to0,\qquad
\max(0,-\lambda_{\min}(\nabla^2f(x_k)))\to0.
$$
每个存在的有限聚点都满足一、二阶必要条件，但并不由此证明聚点一定为局部极小点（高阶鞍点可能有半正定 Hessian），也不直接证明整个位置序列收敛。

若前 $N$ 步所得新点均未满足二阶容差，记
$$
r_*=\min\left(\sqrt{\varepsilon_g/(\sigma+L/2)},\,
\varepsilon_H/(\sigma+L)\right)>0 .
$$
则每次下降至少 $\sigma r_*^3/6$，所以 $N\le6F/(\sigma r_*^3)$。首次达到容差的最坏步数至多该实数界的整数部分加一；当初始点已满足时可零步停止。对固定模型参数与曲率常数，这给出
$$
O\big(\max(\varepsilon_g^{-3/2},\varepsilon_H^{-3})\big)
$$
的联合容差外层次数阶。若只关心一阶容差，可仅使用梯度证书，得到 $O(\varepsilon_g^{-3/2})$，优于前面一般的一阶信赖域 $O(\varepsilon_g^{-2})$ 次数界，但代价是用到精确 Hessian 及精确求解三次模型；不能直接将外层次数和算术总成本等同。

## 108.4 无需已知 Lipschitz 常数的自适应验收

固定 $\eta\in(0,1)$、增长因子 $\gamma>1$、正下界 $\sigma_{\min}>0$，初始 $\sigma_0\ge\sigma_{\min}$。每次试探用当前 $\sigma_k$ 求精确模型全局解 $p_k$。若 $p_k=0$，停止；否则定义
$$
\rho_k=\frac{f(x_k)-f(x_k+p_k)}{D_k},\qquad D_k=-m_{\sigma_k}(p_k)>0 .
$$
采用以下简单规则：

- 若 $\rho_k<\eta$，拒绝，$x_{k+1}=x_k$，$\sigma_{k+1}=\gamma\sigma_k$；
- 若 $\rho_k\ge\eta$，接受，$x_{k+1}=x_k+p_k$，$\sigma_{k+1}=\max(\sigma_{\min},\sigma_k/\gamma)$。

算法不需要输入 $L$，其分析仍依赖一个有限的 $L$。当 $\sigma_k\ge L/2$ 时，模型上界给 $\rho_k\ge1>\eta$，所以拒绝必有 $\sigma_k<L/2$。因而全部 $\sigma_k$ 保持在
$$
\sigma_{\min}\le\sigma_k\le\sigma_{\max}:=\max(\sigma_0,\gamma L/2).
$$
证明用归纳：接受时不增加，拒绝时更新不超过 $\gamma L/2$。也由此知连续拒绝不能永久发生，因为每次乘 $\gamma>1$ 而参数有上界。

记在前 $N$ 次试探中接受次数 $A_N$、拒绝次数 $R_N$。拒绝将参数乘 $\gamma$，接受时因下界截断使参数至少除以 $\gamma$（即可能降得更少），故
$$
\sigma_N\ge\sigma_0\gamma^{R_N-A_N},\qquad
R_N\le A_N+\frac{\log(\sigma_{\max}/\sigma_0)}{\log\gamma}.
$$
这把失败试探次数控制成接受次数的线性函数，并附有限的起始参数调整开销。若每次均重新求模型，实际总求解次数就是二者之和；当前点不变时梯度及 Hessian 可缓存。

## 108.5 自适应法的联合容差界

在接受试探上，真实下降满足
$$
f(x_k)-f(x_{k+1})\ge\eta D_k\ge\frac{\eta\sigma_{\min}}6\|p_k\|^3,
$$
拒绝时目标不变。因此接受步的 $\|p_k\|^3$ 之和至多 $6F/(\eta\sigma_{\min})$。参数统一上界使新点证书可用 $\sigma_{\max}$ 代替 $\sigma_k$。令
$$
\widehat r_*=\min\left(
\sqrt{\frac{\varepsilon_g}{\sigma_{\max}+L/2}},
\frac{\varepsilon_H}{\sigma_{\max}+L}
\right).
$$
只要某接受步的新点仍不达标，就有 $r_k>\widehat r_*$，耗用目标预算至少 $\eta\sigma_{\min}\widehat r_*^3/6$。因而在首次达标之前完成且仍未达标的接受步次数至多 $6F/(\eta\sigma_{\min}\widehat r_*^3)$，最多再需要一次达标接受步。拒绝计数由第4节控制，因此接受和拒绝合计仍为
$$
O\big(\max(\varepsilon_g^{-3/2},\varepsilon_H^{-3})\big)
$$
（另含一个与容差无关的参数对数项），其中常数依赖 $L,\sigma_0,\sigma_{\min},\eta,\gamma,F$。若无限迭代，则有无限接受步且其长度趋零，接受后的点梯度和负曲率残差趋零。同一接受点与下一次接受之间的拒绝不改变点，因此全迭代序列亦具有上述两类驻点残差趋零性质。

注意这些结论是基于精确三次子问题的可检验证书。本章不宣称任意近似求解都满足相同界；若改为近似步，必须要求适当的模型下降、模型梯度残差及负曲率控制并重新推导新点证书。

## 习题

<div data-mb-exercise="ch108-ex01">

由 Hessian Lipschitz 推导梯度及函数 Taylor 余量，并说明固定 $\sigma\ge L/2$ 时模型是目标增量上界。

</div>
<div data-mb-exercise="ch108-ex02">

用精确三次子问题证书推导新点梯度和最小 Hessian 特征值的界，给联合容差失败时的步长下界。

</div>
<div data-mb-exercise="ch108-ex03">

证明固定参数下的步长三次和预算与联合容差复杂度，并说明聚点性质的准确范围。

</div>
<div data-mb-exercise="ch108-ex04">

对自适应验收法证明参数上界和拒绝次数上界，解释为何不可能无限连续拒绝。

</div>
<div data-mb-exercise="ch108-ex05">

推导自适应法的联合容差外层次数阶，并证明无限迭代的全序列一、二阶残差趋零。

</div>

[本章习题解答](SOLUTIONS.md#第一百零八章)
