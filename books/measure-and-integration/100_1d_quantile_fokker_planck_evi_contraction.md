# 第一百章　一维 Fokker–Planck 方程的分位数梯度流与演化变分不等式

上一章把相对熵的位移凸性写成分位函数在 $L^2(0,1)$ 中的强凸性，并识别了其梯度。现在我们以同一紧区间上的反射扩散为例，证明概率演化在分位坐标中满足普通梯度流方程，并由此推出演化变分不等式、两解距离收缩及熵向平衡的指数衰减。这些结论对下述已有的平滑正解证明；不将演化估计误当作偏微分方程一般弱解的存在性定理。

## 100.1 无通量扩散及分位时间导数

继续使用 $V\in C^2([a,b])$ 和 $\gamma(dx)=Z^{-1}e^{-V(x)}dx$。设 $\rho_t(x)$ 为严格正的平滑概率密度，满足
$$
\partial_t\rho_t=\partial_x(\partial_x\rho_t+V'\rho_t),\qquad
\partial_x\rho_t+V'\rho_t=0\quad(x=a,b).
$$
在每个紧时间区间内假设 $\rho_t$ 连同所需时间及空间导数连续（空间至少二阶，时间至少一阶），且 $\rho_t$ 有正下界；在这些条件下，下面的换元、逐时微分和分部积分合法。无通量边界使总质量守恒：
$$
\frac d{dt}\int_a^b\rho_t(x)dx=[\partial_x\rho_t+V'\rho_t]_a^b=0.
$$
因此初始总质量为 $1$ 时一直为 $1$。

记累计分布 $F_t(x)=\int_a^x\rho_t(y)\,dy$，积分方程并用左端通量为零，得到
$$
\partial_t F_t(x)=\partial_x\rho_t(x)+V'(x)\rho_t(x).
$$
令 $Q_t$ 为逆函数，恒等式 $F_t(Q_t(u))=u$ 给
$$
\partial_t Q_t(u)=-\frac{\partial_x\rho_t(Q_t(u))}{\rho_t(Q_t(u))}-V'(Q_t(u)).
$$
第99章已求出右端为 $-G_{Q_t}(u)$，所以
$$
\partial_tQ_t=\frac{\partial_u^2Q_t}{(\partial_uQ_t)^2}-V'(Q_t)=-G_{Q_t}.
$$
端点保持 $Q_t(0)=a,Q_t(1)=b$，对应 $\partial_tQ_t=0$。无通量条件保证上式右端在相应端点同样为零。这里时间微分与分位参数微分明确区分。

## 100.2 演化变分不等式 EVI

设 $V''\ge\kappa$。对于任意固定的严格正 $C^1$ 概率密度 $\eta$，其分位函数为 $R$，定义 $D(t)=\tfrac12W_2^2(\mu_t,\eta)=\tfrac12\|Q_t-R\|_2^2$。由分位时间方程，
$$
D'(t)=-\langle Q_t-R,G_{Q_t}\rangle=\langle G_{Q_t},R-Q_t\rangle.
$$
将第99章一阶强凸不等式移项，得到
$$
\boxed{
\frac12\frac d{dt}W_2^2(\mu_t,\eta)
+\frac\kappa2 W_2^2(\mu_t,\eta)+H(\mu_t\mid\gamma)
\le H(\eta\mid\gamma).
}
$$
这就是相对熵的演化变分不等式（evolution variational inequality，EVI）。它同时控制距离变化和能量差，不需要先选择 $\eta=\gamma$；代入不同参照概率给出不同的估计。

当 $\kappa$ 为任意实数，一个直接的积分形式是
$$
e^{\kappa t}D(t)-D(0)
\le\int_0^t e^{\kappa s}\big[H(\eta\mid\gamma)-H(\mu_s\mid\gamma)\big]\,ds.
$$
这由 $D'+\kappa D\le H(\eta\mid\gamma)-H(\mu_t\mid\gamma)$ 乘积分因子得到。取 $\kappa=0$ 时不用除以 $\kappa$，所以不会产生奇异分母。它比只估计距离的单独不等式保留了更多熵耗散信息。

## 100.3 两解收缩与唯一性

设 $\mu_t,\widetilde\mu_t$ 是同一势函数、同一区间、同样无通量条件下的两条平滑正解，分位函数为 $Q_t,\widetilde Q_t$。同时对两者微分：
$$
\frac12\frac d{dt}\|Q_t-\widetilde Q_t\|_2^2
=-\langle G_{Q_t}-G_{\widetilde Q_t},Q_t-\widetilde Q_t\rangle
\le-\kappa\|Q_t-\widetilde Q_t\|_2^2.
$$
最后一步是第99章的强单调性。因此乘以 $e^{2\kappa t}$，得到收缩（$\kappa<0$ 时为可能扩张的稳定界）
$$
W_2(\mu_t,\widetilde\mu_t)\le e^{-\kappa t}W_2(\mu_0,\widetilde\mu_0).
$$
若初始分布相同，则距离恒为零；由距离非退化性，两平滑概率解相同。所以在所声明的解类内初值问题至多一个解。注意这不是存在性证明，也不能无额外验证就将结果用于不满足边界条件的解。

参考密度 $\rho_\gamma=Z^{-1}e^{-V}$ 满足 $\rho_\gamma'+V'\rho_\gamma=0$，是平稳解。与它比较得到
$$
W_2(\mu_t,\gamma)\le e^{-\kappa t}W_2(\mu_0,\gamma).
$$
即使 $\kappa=0$，该距离也不增加；$\kappa>0$ 时有明确指数速率。若只用上一节 EVI 并丢掉非负熵，得到的平方距离速率为 $e^{-\kappa t}$，弱于此处两解比较的 $e^{-2\kappa t}$；也可以保留运输-熵下界使 EVI 给出相同的强速率。

## 100.4 熵耗散与信息

记 $H(t)=H(\mu_t\mid\gamma)$。从密度表达式逐时微分，利用总质量的导数为零，
$$
H'(t)=\int_a^b(\log\rho_t+V)\partial_t\rho_t\,dx
=-\int_a^b\rho_t|(\log\rho_t+V)'|^2\,dx=-I(\mu_t\mid\gamma).
$$
第二个等号是分部积分，边界项为 $(\log\rho_t+V)(\rho_t'+V'\rho_t)$，由无通量条件为零。也可直接用分位能量的微分 $H'=\langle G_Q,\partial_tQ\rangle=-\|G_Q\|_2^2$ 得到同一公式。能量随时间非增，且
$$
H(t)+\int_0^t I(\mu_s\mid\gamma)\,ds=H(0).
$$
若 $\kappa>0$，由第99章对数 Sobolev 估计 $I\ge2\kappa H$，知 $H'\le-2\kappa H$，积分因子给出 $H(t)\le e^{-2\kappa t}H(0)$。再利用运输-熵不等式，
$$
W_2^2(\mu_t,\gamma)\le\frac2\kappa e^{-2\kappa t}H(0).
$$
这个界与两解收缩不同：两解收缩的初始前因子是 $W_2^2(\mu_0,\gamma)$，通常更小，而熵衰减另行控制了信息耗散的时间积分。在解全时间存在的前提下，$H(t)\to0$，故 $\int_0^\infty I(\mu_s\mid\gamma)ds=H(0)$。

## 100.5 平衡、边界与可观测结论

平滑严格正的平稳解满足 $\partial_x(\rho'+V'\rho)=0$，因此通量为常数。边界条件逼使常数为零，解一阶方程 $(\log\rho)'=-V'$，再由质量归一化得 $\rho=\rho_\gamma$。这一唯一平衡结论不需要 $\kappa>0$；正曲率用在明确指数稳定性。若 $\kappa>0$、$A:[a,b]\to\mathbb R$ 为 Lipschitz 观测，则借助一维分位耦合和 Cauchy–Schwarz，
$$
\left|\int A\,d\mu_t-\int A\,d\gamma\right|
\le\operatorname{Lip}(A)\int_0^1|Q_t-Q_\gamma|\,du
\le\operatorname{Lip}(A)e^{-\kappa t}W_2(\mu_0,\gamma).
$$
这把概率空间中的收敛转化为具体观测的误差界，而没有要求 $A$ 本身参与扩散方程。它控制 Lipschitz 观测，不应被扩张为任意有界可测观测的同一速率。

## 习题

<div data-mb-exercise="ch100-ex01">

从无通量方程证明质量守恒、累计分布时间导数及分位梯度流公式，核对端点为何固定。

</div>
<div data-mb-exercise="ch100-ex02">

证明 EVI 及其积分因子形式。对于固定参照 $\eta$，说明取 $\kappa=0$ 时能推出怎样的距离和熵积分不等式。

</div>
<div data-mb-exercise="ch100-ex03">

由强单调性推导两解 $W_2$ 收缩及平滑正解唯一性；比较以平衡为参照时 EVI 的两个不同平方距离速率。

</div>
<div data-mb-exercise="ch100-ex04">

分别从密度方程与分位梯度流导出相对熵耗散恒等式，并在 $\kappa>0$ 时证明熵的指数衰减及无穷时间信息积分公式。

</div>
<div data-mb-exercise="ch100-ex05">

求出无通量方程唯一的平滑正平衡，说明它不要求正曲率；再由 $W_2$ 收缩推出任意 Lipschitz 观测的误差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百章)
