# 第四十章　阻尼能否阻止 Hamilton–Jacobi 图折叠，折叠后如何继续取单值解

当 Hamiltonian 中加入与高度成比例的项时，接触轨道的动量会随时间收缩，而底点可能还会发生碰撞。我们将对平坦环面上的二次动能与线性阻尼组合进行完整的特征线求解，算出它避免图投影退化的精确阈值。当初始曲率太负导致折叠时，普通经典解不再适用，不过仍能用一个带折扣的 Hopf–Lax 最小化公式选出自然的连续单值解。

## 40.1 精确特征线与一个有限的有效时间

在 $J^1(T^n)$ 中取平坦底度量，固定 $\lambda>0$，设

$$
H(q,p,z)=-\tfrac12|p|^2-\lambda z .
$$

按[上一章接触 Hamilton–Jacobi 方程](39_contact_hamilton_jacobi_and_legendrian_graph_flow.md)的符号，图函数满足

$$
\partial_t u+\tfrac12|\nabla u|^2+\lambda u=0.
\tag{40.1}
$$

特征线的底点和动量满足 $\dot q=p,\dot p=-\lambda p$，高度满足 $\dot z+\lambda z=|p|^2/2$。从初始 $j^1u_0$ 出发，记初始底点 $a$、初始梯度 $p_0=\nabla u_0(a)$，令

$$
\tau(t)=\frac{1-e^{-\lambda t}}{\lambda}.
$$

在覆盖空间中精确求解（底点再模格子）：

$$
\boxed{
\begin{aligned}
q_t(a)&=a+\tau(t)p_0,\\
p_t(a)&=e^{-\lambda t}p_0,\\
z_t(a)&=e^{-\lambda t}
\left(u_0(a)+\tfrac12\tau(t)|p_0|^2\right).
\end{aligned}}
\tag{40.2}
$$

这里 $\tau(t)$ 从零严格递增，但上界为 $1/\lambda$。因此无阻尼 Hamilton–Jacobi 图演化中的时间参数，被阻尼换成一个始终有限的有效时间。该事实也能从直接的变量替换看出：令 $v(\tau,q)=e^{\lambda t}u(t,q)$，则 $d\tau/dt=e^{-\lambda t}$，(40.1) 化为

$$
\partial_\tau v+\tfrac12|\nabla v|^2=0,\qquad v(0,q)=u_0(q).
\tag{40.3}
$$

这种变换精确地消去线性高度项，而不是只在小阻尼下成立的近似。

## 40.2 经典图避免焦散的阈值

设初始 $u_0$ 光滑周期，在紧环面上定义

$$
K=\max\left(0,\ -\min_a\lambda_{\min}(D^2u_0(a))\right).
$$

于是 $D_aq_t=I+\tau D^2u_0(a)$ 所有本征值在 $\tau K<1$ 时严格正。由上一章紧环面投影的论证，$q_t$ 是全局微分同胚，(40.2) 给经典单值喷流图。

若 $K>0$，由于最负曲率在某一点达到，在 $\tau=1/K$ 时该点投影微分恰有零特征值；而在更早的时刻所有微分严格可逆，故首次奇异时间（若能达到）正是这一值。由于 $\tau(t)<1/\lambda$，得到两种情况：

$$
\boxed{
\begin{cases}
\lambda\ge K:&\text{任意有限正时间都保持经典光滑图},\\
0<\lambda<K:&\displaystyle
t_*=-\frac1\lambda\log(1-\lambda/K)
\text{ 为首次投影奇异时间}.
\end{cases}}
\tag{40.4}
$$

若 $K=0$，第一种情形自然成立；若 $\lambda=K>0$，有效时间只能在无限远逼近 $1/K$，而任何有限时刻仍未达到。投影奇异点处完整接触流仍光滑，不能说 Hamilton 系统本身发散。

例如一维环面上 $u_0(a)=A\cos(2\pi a)$，$A>0$，则 $K=4\pi^2 A$，最负 Hessian 出现在 $a=0$ 模一。临界有效时间时局部提升

$$
q_{t_*}(a)=a-\frac{\sin(2\pi a)}{2\pi}
=\frac{(2\pi)^2}{6}a^3+O(a^5).
$$

同时 $p_{t_*}'(0)=-e^{-\lambda t_*}K\ne0$，所以完整喷流的切向量仍非零，正如上一章预测。此时底投影虽在这一点附近可能仍单射，却已不是光滑逆的图坐标；再增大有效时间，投影微分在零点变负，故不能继续成为全局光滑单值喷流图。

## 40.3 严格可逆阶段的 Hopf–Lax 最小化

将周期初值提升到 $\mathbb R^n$。对 $\tau>0$ 定义

$$
Q_\tau u_0(q)=\min_{a\in\mathbb R^n}
\left[u_0(a)+\frac{\|q-a\|^2}{2\tau}\right].
\tag{40.5}
$$

使用覆盖空间全部 $a$，自然包括可能绕过环面边界的路径；因 $u_0$ 周期有界、二次项无穷远强制，最小值存在，并且关于 $q$ 周期。若 $\tau K<1$，被最小化函数的 Hessian 至少为 $(1/\tau-K)I>0$，所以严格凸且有唯一极小点 $a(q)$，其条件为

$$
q=a+\tau\nabla u_0(a).
$$

这恰为 (40.2) 的底投影反解；在极小点有 $\|q-a\|^2/(2\tau)=\tau|\nabla u_0(a)|^2/2$，因此 $Q_\tau u_0(q)$ 与 (40.2) 的有效高度完全一致。

故可以在所有 $t\ge0$ 定义折扣演化

$$
\boxed{
S_tu_0(q)=e^{-\lambda t}Q_{\tau(t)}u_0(q),
\qquad Q_0u_0=u_0 .
}
\tag{40.6}
$$

它在图可逆阶段给原经典解，而超过焦散之后仍由最小值选出连续单值函数。此时不能认为 $S_tu_0$ 的光滑喷流图一定等于整个接触流的 Legendrian；后者可能包含其他没有被选为最小值的分支。

## 40.4 折扣变分解组成半群，并满足粘性方程

普通 Hopf–Lax 算子在平坦空间满足 $Q_sQ_t=Q_{s+t}$。确实对固定起点 $a$ 和终点 $q$，经过中间点 $b$ 的总代价

$$
\frac{|b-a|^2}{2t}+\frac{|q-b|^2}{2s}
$$

在 $b=(sa+tq)/(s+t)$ 达到最小值 $|q-a|^2/[2(s+t)]$（配方可直接核对）。因此对 $a,b$ 逐次取全局最小与一步求最小相同。对正数 $c$，$Q_s(cf)=cQ_{cs}f$，又 $\tau(s+t)=\tau(t)+e^{-\lambda t}\tau(s)$。于是

$$
S_sS_t f=e^{-\lambda(s+t)}
Q_{e^{-\lambda t}\tau(s)+\tau(t)}f=S_{s+t}f.
$$

取最小值对函数的一致范数距离至多一 Lipschitz（每个候选代价差都在该距离以内），故还得到

$$
\boxed{\|S_t f-S_t g\|_\infty
\le e^{-\lambda t}\|f-g\|_\infty .}
\tag{40.7}
$$

最后说明即使函数不光滑，(40.6) 仍满足粘性意义下的 (40.1)。先对周期 Lipschitz 初值考虑 $v(\tau,q)=Q_\tau u_0(q)$，它连续：空间 Lipschitz 常数不增（在取最小式中平移 $q$ 和候选 $a$），时间连续性由半群和 $\|Q_hf-f\|_\infty\le L^2h/2$ 得出，其中 $L$ 是空间 Lipschitz 常数，后者由 $f(a)\ge f(q)-L|q-a|$ 及二次式最小化核对。

粘性解的定义是在光滑测试函数从上接触时要求方程左侧不大于零，从下接触时要求不小于零。设光滑 $\varphi$ 在 $(\tau,q)$ 从上接触 $v$，且 $\tau>0$。由动态规划 $Q_h$，对任意固定向量 $\xi$ 取候选 $b=q-h\xi$，小 $h>0$ 时

$$
\varphi(\tau,q)=v(\tau,q)
\le\varphi(\tau-h,q-h\xi)+h|\xi|^2/2 .
$$

除以 $h$ 取极限，得 $\varphi_\tau+\nabla\varphi\cdot\xi-|\xi|^2/2\le0$ 对所有 $\xi$，在 $\xi=\nabla\varphi$ 取值得 $\varphi_\tau+|\nabla\varphi|^2/2\le0$。

若 $\varphi$ 从下接触，改在动态规划中选择真实极小点 $b_h$。与候选 $q$ 比较且用空间 Lipschitz 常数 $L$，得 $|q-b_h|^2/(2h)\le L|q-b_h|$，所以 $|q-b_h|\le2Lh$。取子列令 $(q-b_h)/h\to\xi$，因为局部接触点邻域内 $v\ge\varphi$，由最小等式得到 $\varphi(\tau,q)\ge\varphi(\tau-h,b_h)+|q-b_h|^2/(2h)$。除以 $h$ 取极限给 $\varphi_\tau+\nabla\varphi\cdot\xi-|\xi|^2/2\ge0$，进而 $\varphi_\tau+|\nabla\varphi|^2/2\ge0$。故 (40.5) 在粘性意义满足 (40.3)，并连续回到初值。通过第 40.1 节严格递增的有效时间及正值指数变换，光滑测试函数的上下接触同样变换，得 (40.6) 是 (40.1) 的粘性解。这给出了焦散之后的一份具体延拓及其收缩性质，不需要把多值的接触图强行当作经典光滑解继续使用。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 独立由特征系求解 $\dot p=-\lambda p,\ \dot q=p$ 和 $\dot z+\lambda z=|p|^2/2$，得到 (40.2)。解释有效时间的范围。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 在一维环面上取 $u_0(a)=\cos(2\pi a)/(2\pi^2)$，求 $K$。若 $\lambda=1$，计算图首次奇异时间；若 $\lambda=2$，有限时刻是否还有奇异？

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 在 $\mathbb R$ 上取二次初值 $u_0(a)=c a^2/2$、$c>0$，计算 (40.5) 的唯一极小点及折扣解 (40.6)，直接验证 (40.1)。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 对两个初值常数分别为 $c,d$，计算 $S_t c,S_t d$。说明 (40.7) 的收缩常数在一般情形下不能再减小，并验证半群关系。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 设 $f$ 在平坦环面上为 $L$-Lipschitz。证明 $Q_\tau f$ 的空间 Lipschitz 常数不增加，并证明动态规划的真实最小点 $b_h$ 满足 $|q-b_h|\le2Lh$。解释这个控制对粘性下接触测试的重要性。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
