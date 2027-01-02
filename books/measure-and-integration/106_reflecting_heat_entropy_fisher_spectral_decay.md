# 第一百零六章　反射热流的相对熵、Fisher 信息耗散与谱衰减

上一章已经通过显式反射热核构造了任意区间概率初值的弱热方程解，并证明在正时间其密度严格正且光滑。这使得之前只在变分中得到的熵上界可以加强为真正的时间导数恒等式。尤其在均匀参考概率下，热流的两个基本量分别是相对熵和 Fisher 信息。本章计算这两个量的耗散，利用余弦谱给出精确平方距离衰减及熵的领先渐近，并说明在仅有限熵初值时导数关系如何安全地积分回零时刻。

## 106.1 正时间密度的熵导数

保持 $I=[0,1]$、$V=0$，设 $\rho_t(x)$ 是第105章反射热核的概率密度，允许 $\mu_0$ 为任意概率。对每个 $t>0$，$\rho_t$ 是严格正光滑函数，并有 $\partial_t\rho_t=\partial_{xx}\rho_t$、$\partial_x\rho_t(0)=\partial_x\rho_t(1)=0$。定义
$$
H(t)=\int_0^1\rho_t\log\rho_t\,dx,\qquad
I(t)=\int_0^1\frac{(\partial_x\rho_t)^2}{\rho_t}\,dx .
$$
$H$ 是相对于均匀概率的熵，$I$ 为 Fisher 信息。因正时间任一紧时间区间上核及导数一致有界且密度有正下界，可在积分内求导。以反射条件作分部积分，
$$
H'(t)=\int_0^1(1+\log\rho_t)\partial_{xx}\rho_t\,dx
=-\int_0^1\frac{(\partial_x\rho_t)^2}{\rho_t}\,dx=-I(t).
$$
所以从任意 $0<s<t$ 都有精确恒等式
$$
\boxed{H(t)+\int_s^t I(r)dr=H(s).}
$$
这比单独证明 $H$ 非增更强，明确指定了流失的熵是累积的 Fisher 信息。

若初始概率具有有限熵 $H(0)<\infty$，还可将恒等式传回零时刻。由核 $K_t$ 对每个 $x$ 的 $y$ 积分为一，及凸函数 $v\log v$，对初始密度 $\rho_0$ 逐点使用 Jensen 得
$$
\rho_t(x)\log\rho_t(x)
\le\int_0^1 K_t(x,y)\rho_0(y)\log\rho_0(y)dy.
$$
积分用另一方向的质量一给 $H(t)\le H(0)$（负部有界、正部可积，所以合法换序）。另一方面 $\mu_t\Rightarrow\mu_0$，第101章熵下半连续给 $H(0)\le\liminf_{t\downarrow0}H(t)$。故 $H(t)\to H(0)$，令 $s\downarrow0$ 并用 $I\ge0$ 的单调积分极限得
$$
H(t)+\int_0^t I(r)dr=H(0).
$$
若初始熵无穷，下半连续给 $H(t)\to+\infty$ 当 $t\downarrow0$，此时只保留正时间的有限恒等式，不能以零时刻有限熵预算开始。

## 106.2 Fisher 信息的进一步耗散

记 $v=\log\rho$，短写 $\rho=\rho_t$。由热方程，$v_t=v_{xx}+v_x^2$，且两端 $v_x=0$。因为 $I(t)=\int\rho v_x^2$，直接对时间求导：
$$
\begin{aligned}
I'
&=\int \rho_{xx}v_x^2+2\int\rho v_x(v_{xxx}+2v_xv_{xx})\\
&=-2\int\rho v_x^2v_{xx}+2\int\rho v_x v_{xxx}
 +4\int\rho v_x^2v_{xx}\\
&=2\int\rho v_x v_{xxx}+2\int\rho v_x^2v_{xx}.
\end{aligned}
$$
第二行的分部积分边界项为 $\rho_xv_x^2$，因 Neumann 条件零。再次对 $v_{xxx}$ 分部积分，边界项 $\rho v_xv_{xx}$ 也为零，又因 $\rho_x=\rho v_x$，得到
$$
\int\rho v_xv_{xxx}=-\int\rho v_{xx}^2-\int\rho v_x^2v_{xx}.
$$
因此
$$
\boxed{I'(t)=-2\int_0^1\rho_t\big(\partial_{xx}\log\rho_t\big)^2dx\le0.}
$$
从而 $H''(t)=-I'(t)\ge0$，熵随物理时间是递减凸函数。如果某个正时刻 $I(t)=0$，则 $\rho_x=0$（连续性及正密度），归一质量使 $\rho=1$；如果 $I'(t)=0$，则 $v_{xx}=0$，$v_x$ 为常数且由边界条件为零，也得到均匀密度。这个耗散公式是明确的零势能、平直区间结论；非恒定势能时进一步求 Fisher 导数会出现势能曲率项。

## 106.3 余弦谱与精确平方误差

记初始余弦矩 $a_n=\int\cos(n\pi x)d\mu_0(x)$，则 $|a_n|\le1$。第105章的谱式给
$$
\rho_t(x)-1=2\sum_{n\ge1}a_n e^{-n^2\pi^2 t}\cos(n\pi x),
$$
正时间一致收敛。定义相对于均匀概率的平方误差 $D(t)=\int_0^1(\rho_t-1)^2dx$（也就是 $\chi^2$ 散度）。利用余弦正交性，
$$
\boxed{D(t)=2\sum_{n\ge1}a_n^2e^{-2n^2\pi^2t}.}
$$
对 $s>0,t\ge s$，逐模式比较给 $D(t)\le e^{-2\pi^2(t-s)}D(s)$。若 $\mu_0$ 已具有平方可积密度，Parseval 也给 $D(0)=2\sum a_n^2$，所以从零时刻有同一界。等号可以在仅第一非平凡余弦模的初值取到：取 $\rho_0(x)=1+\epsilon\cos(\pi x)$（$0<|\epsilon|<1$），其密度严格正且 $D(t)=\epsilon^2 e^{-2\pi^2t}/2$。因此 $2\pi^2$ 为该平方误差统一衰减指数的最大可能值。

如需从正时间给定事先上界，不必知道初始密度是否平方可积。由于 $|a_n|\le1$，
$$
D(t)\le2\sum_{n\ge1}e^{-2n^2\pi^2t}
\le \frac{2e^{-2\pi^2 t}}{1-e^{-2\pi^2t}},\qquad t>0,
$$
最后用 $n^2\ge n$ 的几何级数。用同一方式有 $\|\rho_t-1\|_\infty\le2e^{-\pi^2t}/(1-e^{-\pi^2t})$，指出所有概率初值在长时间均匀趋于一。这个估计在 $t\downarrow0$ 发散，符合可能存在的奇异初值。

## 106.4 熵的长时间渐近与运输误差保证

由 $\log v\le v-1$，对概率密度 $\rho$ 有
$$
0\le H(\rho)=\int\rho\log\rho
\le\int\rho(\rho-1)=\int(\rho-1)^2
$$
（末式使用 $\int\rho=1$）。因此正时间起熵亦有从平方误差导出的指数上界 $H(t)\le e^{-2\pi^2(t-s)}D(s)$；这不是声称初始熵自身的锐指数不等式。要计算领先渐近，若 $\mu_0$ 非均匀，则由余弦矩确定性，存在最小 $n_0\ge1$ 满足 $a_{n_0}\ne0$。用 $|a_n|\le1$ 及指数支配收敛（固定 $t_0>0$ 后所有更高频尾由相应指数级数控制），
$$
D(t)e^{2n_0^2\pi^2t}\longrightarrow 2a_{n_0}^2.
$$
又令 $w_t=\rho_t-1$，其均匀范数趋零、积分为零。在 $|w|\le1/2$ 上 Taylor 给 $(1+w)\log(1+w)=w+\tfrac12w^2+O(|w|^3)$，于是
$$
H(t)=\frac12 D(t)+O(\|w_t\|_\infty D(t)).
$$
从而
$$
\boxed{H(t)=a_{n_0}^2e^{-2n_0^2\pi^2t}(1+o(1)),\qquad t\to\infty.}
$$
均匀初值时所有非零余弦矩为零，热流恒为均匀、熵恒零。这样长时间指数率由初值中第一个非零模决定，且熵的渐近系数来自平方误差的一半。

最后可把平方误差转为概率运输误差的简单证书。令 $\gamma=dx$，概率密度共同部分为 $\min(\rho,1)dx$，剩余两边质量相同且等于 $\mathrm{TV}(\mu,\gamma)=\tfrac12\|\rho-1\|_1$。将共同部分恒等耦合，剩余部分若质量正则用归一化乘积耦合并乘该质量。由于区间直径一，运输平方成本至多剩余质量，故
$$
W_2(\mu,\gamma)^2\le \tfrac12\|\rho-1\|_1\le\tfrac12\sqrt{D}.
$$
因而 $W_2(\mu_t,\gamma)\le D(t)^{1/4}/\sqrt2$。这是从谱平方误差直接得到的可计算运输上界，未声称它是最优运输衰减指数。

## 习题

<div data-mb-exercise="ch106-ex01">

证明正时间熵导数等于负 Fisher 信息，并说明有限熵初值时如何令起始时间下降到零。

</div>
<div data-mb-exercise="ch106-ex02">

计算 Fisher 信息导数，证明熵随时间凸，并解释 Fisher 导数等于零对应的密度。

</div>
<div data-mb-exercise="ch106-ex03">

由余弦正交性导出平方误差精确谱式，证明其衰减指数 $2\pi^2$ 的锐性。

</div>
<div data-mb-exercise="ch106-ex04">

证明非均匀初值的熵首项由最小非零余弦模确定，并解释 $H(t)\le D(t)$ 为何不是初始熵本身的指数衰减证明。

</div>
<div data-mb-exercise="ch106-ex05">

利用共同部分加剩余乘积耦合推导 $W_2^2\le\frac12\sqrt D$。对 $\rho_0=1+\epsilon\cos(\pi x)$ 给相应明确时间上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零六章)
