# 第一百章　一维 Fokker–Planck 方程的分位数梯度流与演化变分不等式

本章研究紧区间上的一维反射 Fokker–Planck 方程。利用第99章相对熵在分位数坐标 $L^2(0,1)$ 中的位移凸性与一阶变分公式，将概率密度的演化表示为分位数梯度流，证明演化变分不等式、两解的运输距离稳定性及正曲率条件下的熵指数衰减。以下结论限于满足规定正则性和边界条件的已有解，不包含一般弱解的存在性证明。

## 100.1 无通量边界条件与分位数的时间导数

继续使用 $V\in C^2([a,b])$ 和 $\gamma(dx)=Z^{-1}e^{-V(x)}dx$。设 $\rho_t(x)$ 为定义在共同时间区间 $[0,T]$（或全时间）上、固定 $a<b$ 区间中的严格正平滑概率密度，满足
$$
\partial_t\rho_t=\partial_x(\partial_x\rho_t+V'\rho_t),\qquad
\partial_x\rho_t+V'\rho_t=0\quad(x=a,b).
$$
假设在每个紧时间区间上 $\rho_t$ 及所需的时间与空间导数均连续（空间至少二阶，时间至少一阶），且 $\rho_t$ 有正下界；在这些条件下，以下换元、时间微分与分部积分均成立。无通量边界使总质量守恒：
$$
\frac d{dt}\int_a^b\rho_t(x)dx=[\partial_x\rho_t+V'\rho_t]_a^b=0.
$$
因此初始总质量为 $1$ 时一直为 $1$。

记分布函数 $F_t(x)=\int_a^x\rho_t(y)\,dy$，沿空间变量积分方程，并利用左端的零通量边界条件，得到
$$
\partial_t F_t(x)=\partial_x\rho_t(x)+V'(x)\rho_t(x).
$$
令 $Q_t$ 为逆函数，恒等式 $F_t(Q_t(u))=u$ 给
$$
\partial_t Q_t(u)=-\frac{\partial_x\rho_t(Q_t(u))}{\rho_t(Q_t(u))}-V'(Q_t(u)).
$$
第99章的一阶变分公式给出右端为 $-G_{Q_t}(u)$，所以
$$
\partial_tQ_t=\frac{\partial_u^2Q_t}{(\partial_uQ_t)^2}-V'(Q_t)=-G_{Q_t}.
$$
分位数的端点保持为 $Q_t(0)=a,Q_t(1)=b$，对应 $\partial_tQ_t=0$。零通量边界条件使上式右端在两个端点均为零。式中时间导数与分位参数导数分别用相应偏导数表示。

## 100.2 演化变分不等式（EVI）

设 $V''\ge\kappa$。对于任意固定的具有严格正 $C^1$ 概率密度的概率测度 $\eta$，其分位数函数为 $R$，定义 $D(t)=\tfrac12W_2^2(\mu_t,\eta)=\tfrac12\|Q_t-R\|_2^2$。由分位时间方程，
$$
D'(t)=-\langle Q_t-R,G_{Q_t}\rangle=\langle G_{Q_t},R-Q_t\rangle.
$$
将第99章一阶支撑不等式移项，得到
$$
\boxed{
\frac12\frac d{dt}W_2^2(\mu_t,\eta)
+\frac\kappa2 W_2^2(\mu_t,\eta)+H(\mu_t\mid\gamma)
\le H(\eta\mid\gamma).
}
$$
该式为相对熵的演化变分不等式（evolution variational inequality，EVI）。它同时给出距离平方的变化率与能量差的关系，不要求先取 $\eta=\gamma$；选择不同的参照概率可得到相应估计。

当 $\kappa$ 为任意实数，一个直接的积分形式是
$$
e^{\kappa t}D(t)-D(0)
\le\int_0^t e^{\kappa s}\big[H(\eta\mid\gamma)-H(\mu_s\mid\gamma)\big]\,ds.
$$
这由 $D'+\kappa D\le H(\eta\mid\gamma)-H(\mu_t\mid\gamma)$ 乘以积分因子后积分得到。在 $\kappa=0$ 时不需要除以 $\kappa$，故积分形式仍然成立。该积分不等式同时保留距离与熵的时间积分项。

## 100.3 两解的 Wasserstein 距离稳定性与唯一性

设 $\mu_t,\widetilde\mu_t$ 是满足同一势函数、支撑区间及无通量边界条件的两个光滑正解，分位数函数为 $Q_t,\widetilde Q_t$。计算两分位数函数之间距离平方的时间导数：
$$
\frac12\frac d{dt}\|Q_t-\widetilde Q_t\|_2^2
=-\langle G_{Q_t}-G_{\widetilde Q_t},Q_t-\widetilde Q_t\rangle
\le-\kappa\|Q_t-\widetilde Q_t\|_2^2.
$$
最后一步利用第99章带常数 $\kappa$ 的单调性不等式。因此乘以 $e^{2\kappa t}$，得到稳定性估计（$\kappa<0$ 时为可能扩张的稳定界）
$$
W_2(\mu_t,\widetilde\mu_t)\le e^{-\kappa t}W_2(\mu_0,\widetilde\mu_0).
$$
若初始分布相同，则距离恒为零；由距离的正定性，两平滑概率解相同。因此在规定的解类内，相同初值所对应的解至多一个。该唯一性结论不包含存在性或对其他边界条件的推广。

参考密度 $\rho_\gamma=Z^{-1}e^{-V}$ 满足 $\rho_\gamma'+V'\rho_\gamma=0$，是平稳解。与它比较得到
$$
W_2(\mu_t,\gamma)\le e^{-\kappa t}W_2(\mu_0,\gamma).
$$
当 $\kappa=0$ 时，该距离也不增加；$\kappa>0$ 时得到指数衰减上界。在 $\kappa>0$ 时，若只用上一节 EVI 并舍去非负熵项，得到的平方距离的衰减因子为 $e^{-\kappa t}$，弱于此处两解比较的 $e^{-2\kappa t}$；也可以保留运输-熵下界使 EVI 给出相同的较强衰减上界。

## 100.4 相对熵耗散与 Fisher 信息

记 $H(t)=H(\mu_t\mid\gamma)$。从密度表达式对时间微分，利用总质量的导数为零，
$$
H'(t)=\int_a^b(\log\rho_t+V)\partial_t\rho_t\,dx
=-\int_a^b\rho_t|(\log\rho_t+V)'|^2\,dx=-I(\mu_t\mid\gamma).
$$
第二个等号是分部积分，边界项为 $(\log\rho_t+V)(\rho_t'+V'\rho_t)$，因无通量边界条件而为零。也可利用分位数能量泛函的时间微分 $H'=\langle G_Q,\partial_tQ\rangle=-\|G_Q\|_2^2$ 得到同一公式。相对熵随时间非增，且
$$
H(t)+\int_0^t I(\mu_s\mid\gamma)\,ds=H(0).
$$
若 $\kappa>0$，由第99章对数 Sobolev 不等式 $I\ge2\kappa H$，可得 $H'\le-2\kappa H$，积分因子给出 $H(t)\le e^{-2\kappa t}H(0)$。再利用运输-熵不等式，
$$
W_2^2(\mu_t,\gamma)\le\frac2\kappa e^{-2\kappa t}H(0).
$$
该界与两解的收缩估计有所不同：两解收缩的初始系数是 $W_2^2(\mu_0,\gamma)$，不大于熵估计的相应初始系数，而熵耗散恒等式还给出 Fisher 信息的时间积分。在 $\kappa>0$ 且解全时间存在的前提下，$H(t)\to0$，故 $\int_0^\infty I(\mu_s\mid\gamma)ds=H(0)$。

## 100.5 平稳解的唯一性与 Lipschitz 函数积分估计

平滑严格正的平稳解满足 $\partial_x(\rho'+V'\rho)=0$，因此通量为常数。零通量边界条件使该常数为零，解一阶方程 $(\log\rho)'=-V'$，再由质量归一化得 $\rho=\rho_\gamma$。平稳解的唯一性不需要 $\kappa>0$；正曲率条件用于建立指数衰减界。若 $\kappa>0$、$A:[a,b]\to\mathbb R$ 为 Lipschitz 测试函数，则借助一维分位数耦合和 Cauchy–Schwarz，
$$
\left|\int A\,d\mu_t-\int A\,d\gamma\right|
\le\operatorname{Lip}(A)\int_0^1|Q_t-Q_\gamma|\,du
\le\operatorname{Lip}(A)e^{-\kappa t}W_2(\mu_0,\gamma).
$$
该式把运输距离的收敛估计传递至 Lipschitz 函数的积分误差，不要求测试函数 $A$ 满足同一扩散方程；并不直接给出任意有界可测函数积分的相同收敛速率。

## 100.6 习题

<div data-mb-exercise="ch100-ex01">

从无通量方程证明质量守恒、分布函数的时间导数及分位梯度流公式，说明分位数端点为何固定。

</div>
<div data-mb-exercise="ch100-ex02">

证明 EVI 及其积分因子形式。对于固定参照 $\eta$，说明取 $\kappa=0$ 时能推出怎样的距离和熵积分不等式。

</div>
<div data-mb-exercise="ch100-ex03">

由第99章的单调性不等式推导两解 $W_2$ 距离稳定性、正曲率下的收缩及光滑正解唯一性；比较 $\kappa>0$ 时以平衡为参照的 EVI 的两个不同的平方距离衰减上界。

</div>
<div data-mb-exercise="ch100-ex04">

分别从密度方程与分位梯度流导出相对熵耗散恒等式，并在 $\kappa>0$ 时证明熵的指数衰减；若解全时间存在，再证明无穷时间信息积分公式。

</div>
<div data-mb-exercise="ch100-ex05">

确定无通量方程的唯一光滑正平稳解，说明它不要求正曲率；再在 $\kappa>0$ 时由 $W_2$ 收缩推出任意 Lipschitz 测试函数的积分误差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百章)
