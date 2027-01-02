# 第一百零六章　反射热流的相对熵、Fisher 信息耗散与谱衰减

本章在第105章所得反射热流的正时间光滑性及严格正性基础上，证明相对于均匀概率测度的相对熵与 Fisher 信息的时间导数恒等式。再利用余弦谱计算平方误差的精确衰减及相对熵的首项渐近，并在初值具有有限相对熵时将耗散恒等式延至零时刻。

## 106.1 正时间的相对熵耗散

保持 $I=[0,1]$、$V=0$，设 $\rho_t(x)$ 是第105章反射热核的概率密度，允许 $\mu_0$ 为任意概率。对每个 $t>0$，$\rho_t$ 是严格正光滑函数，并有 $\partial_t\rho_t=\partial_{xx}\rho_t$、$\partial_x\rho_t(0)=\partial_x\rho_t(1)=0$。定义
$$
H(t)=\int_0^1\rho_t\log\rho_t\,dx,\qquad
I(t)=\int_0^1\frac{(\partial_x\rho_t)^2}{\rho_t}\,dx .
$$
$H$ 是相对于均匀概率测度的相对熵，$I$ 为 Fisher 信息。由于任一正时间紧区间上核及所需各阶导数一致有界，且第105.1节的核正下界给出密度在该区间上一致严格正的下界，可在积分号下求导。利用反射边界条件分部积分，
$$
H'(t)=\int_0^1(1+\log\rho_t)\partial_{xx}\rho_t\,dx
=-\int_0^1\frac{(\partial_x\rho_t)^2}{\rho_t}\,dx=-I(t).
$$
因此对任意 $0<s<t$ 均有耗散恒等式
$$
\boxed{H(t)+\int_s^t I(r)dr=H(s).}
$$
该恒等式不仅给出 $H$ 单调不增，还将相对熵之差表示为 Fisher 信息的时间积分。

若初始概率具有有限熵 $H(0)<\infty$，还可将耗散恒等式推广至初始时刻。由核 $K_t$ 对每个 $x$ 关于 $y$ 的积分为一，并利用凸函数 $v\log v$，对初始密度 $\rho_0$ 逐点应用 Jensen 不等式可得
$$
\rho_t(x)\log\rho_t(x)
\le\int_0^1 K_t(x,y)\rho_0(y)\log\rho_0(y)dy.
$$
对空间变量积分，利用另一方向的核积分归一化，得到 $H(t)\le H(0)$（负部有界，正部可积，可以交换积分顺序）。另一方面 $\mu_t\Rightarrow\mu_0$，第101章熵的下半连续性给出 $H(0)\le\liminf_{t\downarrow0}H(t)$。故 $H(t)\to H(0)$，令 $s\downarrow0$ 并由 $I\ge0$ 及单调收敛定理得到
$$
H(t)+\int_0^t I(r)dr=H(0).
$$
若初始熵无穷，下半连续性给出 $H(t)\to+\infty$ 当 $t\downarrow0$，此时从零时刻起不能得到有限的熵耗散积分上界。

## 106.2 Fisher 信息耗散恒等式

记 $v=\log\rho$，简记 $\rho=\rho_t$。由热方程，$v_t=v_{xx}+v_x^2$，并且在两端有 $v_x=0$。因为 $I(t)=\int\rho v_x^2$，对时间求导：
$$
\begin{aligned}
I'
&=\int \rho_{xx}v_x^2+2\int\rho v_x(v_{xxx}+2v_xv_{xx})\\
&=-2\int\rho v_x^2v_{xx}+2\int\rho v_x v_{xxx}
 +4\int\rho v_x^2v_{xx}\\
&=2\int\rho v_x v_{xxx}+2\int\rho v_x^2v_{xx}.
\end{aligned}
$$
第二行的分部积分边界项为 $\rho_xv_x^2$，由 Neumann 边界条件为零。再对 $v_{xxx}$ 分部积分，边界项 $\rho v_xv_{xx}$ 也为零，利用 $\rho_x=\rho v_x$，得到
$$
\int\rho v_xv_{xxx}=-\int\rho v_{xx}^2-\int\rho v_x^2v_{xx}.
$$
因此
$$
\boxed{I'(t)=-2\int_0^1\rho_t\big(\partial_{xx}\log\rho_t\big)^2dx\le0.}
$$
从而 $H''(t)=-I'(t)\ge0$，相对熵关于时间非增且为凸函数。如果某个正时刻 $I(t)=0$，则 $\rho_x=0$（连续性及正密度），由质量归一化得到 $\rho=1$；如果 $I'(t)=0$，则 $v_{xx}=0$，$v_x$ 为常数，由边界条件知该常数为零，故密度为均匀密度。该恒等式适用于零势能的区间反射扩散；非恒定势能下 Fisher 信息的时间导数还涉及势能的曲率项。

## 106.3 余弦谱与精确平方误差

记初始余弦矩 $a_n=\int\cos(n\pi x)d\mu_0(x)$，则 $|a_n|\le1$。第105章的谱式给
$$
\rho_t(x)-1=2\sum_{n\ge1}a_n e^{-n^2\pi^2 t}\cos(n\pi x),
$$
根据 $|a_n|\le1$，该级数既在正时间的紧区间上一致绝对收敛，也对固定正时间在空间区间上一致绝对收敛。定义相对于均匀概率的平方误差 $D(t)=\int_0^1(\rho_t-1)^2dx$（即 $\chi^2$ 散度）。利用余弦正交性，
$$
\boxed{D(t)=2\sum_{n\ge1}a_n^2e^{-2n^2\pi^2t}.}
$$
对 $s>0,t\ge s$，逐项比较可得 $D(t)\le e^{-2\pi^2(t-s)}D(s)$。若 $\mu_0$ 已具有平方可积密度，Parseval 也给 $D(0)=2\sum a_n^2$，故衰减估计可取起始时刻为零。仅含第一非零余弦模的初始密度可以达到等号：取 $\rho_0(x)=1+\epsilon\cos(\pi x)$（$0<|\epsilon|<1$），其密度严格正且 $D(t)=\epsilon^2 e^{-2\pi^2t}/2$。因此 $2\pi^2$ 为该平方误差统一衰减指数的锐指数。

还可给出不要求初始测度具有平方可积密度的正时间上界。由于 $|a_n|\le1$，
$$
D(t)\le2\sum_{n\ge1}e^{-2n^2\pi^2t}
\le \frac{2e^{-2\pi^2 t}}{1-e^{-2\pi^2t}},\qquad t>0,
$$
最后一个不等式利用 $n^2\ge n$ 及几何级数求和公式。由同样的估计得到 $\|\rho_t-1\|_\infty\le2e^{-\pi^2t}/(1-e^{-\pi^2t})$，故任意概率初值的热流密度在长时间一致趋于一。这个估计在 $t\downarrow0$ 发散，因此不能用于控制奇异初值处的密度范数。

## 106.4 相对熵的长时间渐近及 Wasserstein 距离估计

由 $\log v\le v-1$，对概率密度 $\rho$（在零处约定 $0\log0=0$；若平方积分无穷则右端为扩展实数 $+\infty$）有
$$
0\le H(\rho)=\int\rho\log\rho
\le\int\rho(\rho-1)=\int(\rho-1)^2
$$
（最后一个等号利用 $\int\rho=1$）。因此从正时间出发可由平方误差界得到相对熵的指数上界 $H(t)\le e^{-2\pi^2(t-s)}D(s)$；但不能据此得到以初始相对熵为系数的锐指数估计。为计算长时间渐近的首项，若 $\mu_0$ 非均匀，则由余弦矩对概率测度的唯一确定性，存在最小 $n_0\ge1$ 满足 $a_{n_0}\ne0$。利用 $|a_n|\le1$ 和支配收敛定理（固定 $t_0>0$ 后所有高频尾项由相应指数级数控制），
$$
D(t)e^{2n_0^2\pi^2t}\longrightarrow 2a_{n_0}^2.
$$
又令 $w_t=\rho_t-1$，其一致范数趋零、积分为零。在 $|w|\le1/2$ 上 Taylor 展开给出 $(1+w)\log(1+w)=w+\tfrac12w^2+O(|w|^3)$，于是
$$
H(t)=\frac12 D(t)+O(\|w_t\|_\infty D(t)).
$$
从而
$$
\boxed{H(t)=a_{n_0}^2e^{-2n_0^2\pi^2t}(1+o(1)),\qquad t\to\infty.}
$$
均匀初值的所有非零阶余弦矩均为零，相应热流恒为均匀分布且相对熵恒为零。非均匀初值的熵衰减指数由其最低非零余弦模确定，渐近系数为平方误差首项系数的一半。

下面利用平方误差估计 Wasserstein 距离。令 $\gamma=dx$，两个概率测度的共同部分为 $\min(\rho,1)dx$，两个剩余部分的质量相同且等于 $\mathrm{TV}(\mu,\gamma)=\tfrac12\|\rho-1\|_1$。将共同部分恒等耦合，剩余部分若其质量为正，则分别归一化后取乘积概率测度，再乘该质量。由于区间直径为一，运输平方成本至多剩余质量，故
$$
W_2(\mu,\gamma)^2\le \tfrac12\|\rho-1\|_1\le\tfrac12\sqrt{D}.
$$
因而 $W_2(\mu_t,\gamma)\le D(t)^{1/4}/\sqrt2$。该式由谱平方误差得到 Wasserstein 距离的上界，不涉及其衰减指数的最优性。

## 106.5 习题

<div data-mb-exercise="ch106-ex01">

证明正时间相对熵的时间导数等于 Fisher 信息的相反数，并说明有限熵初值时如何将耗散恒等式延至初始时刻。

</div>
<div data-mb-exercise="ch106-ex02">

计算 Fisher 信息导数，证明熵随时间凸，并解释 Fisher 信息的时间导数等于零对应的密度。

</div>
<div data-mb-exercise="ch106-ex03">

由余弦正交性导出平方误差精确谱式，证明其衰减指数 $2\pi^2$ 的锐性。

</div>
<div data-mb-exercise="ch106-ex04">

证明非均匀初值的相对熵的首项渐近由最低非零余弦模确定，并解释 $H(t)\le D(t)$ 为何不能直接推出以初始相对熵为系数的指数衰减界。

</div>
<div data-mb-exercise="ch106-ex05">

构造共同部分的恒等耦合及剩余部分的乘积耦合推导 $W_2^2\le\frac12\sqrt D$。对 $\rho_0=1+\epsilon\cos(\pi x)$ 求相应的显式时间上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零六章)
