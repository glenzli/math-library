# 第一百五十二章 整条变分不等式轨迹的插值误差证书

假设只需把平衡点画成一条误差不超过指定容限的曲线，就没有必要分辨每一对几乎同时发生的约束事件。办法是求出若干时刻的方程解，在它们之间插值，再投影回可行集。但只检查两端不够：两端残差可以精确为零，弦线却跨过了折点。与其猜中间是否仍在原活动面，不如用法映射的距离估计直接证明整段误差够小；若能确认整条弦线在一个片区，还可用更便宜、更紧的界。

## 152.1 不认片区也能控制整段误差

设 $C\subseteq\mathbb R^n$ 非空闭凸，$F:\mathbb R^n\to\mathbb R^n$ 全局 $m$-强单调、$L$-Lipschitz，$0<m\le L$，固定任意 $a>0$。沿用[第147章](147_strongly_monotone_vi_normal_map_conditioning.md)的 $\Phi_a,q_a,K_a$，定义 $z(t)=\Phi_a^{-1}(a\beta(t))$、$x(t)=P_Cz(t)$，其中 $\beta(t)=\beta_0+t d$、$\beta_0,d\in\mathbb R^n$。给定 $t_0<t_1$，令 $\Delta=t_1-t_0$、$\lambda=(t-t_0)/\Delta$。已知两个近似方程解 $z_0,z_1$ 和实际法映射残差的上界

$$
\|\Phi_a(z_j)-a\beta(t_j)\|\le E_j,\qquad j=0,1 .
$$

插值用 $\widehat z(t)=(1-\lambda)z_0+\lambda z_1$；实际输出是 $\widehat x(t)=P_C\widehat z(t)$，不是把两个可行端点再次连成直线。此输出在全部时刻都可行，因为它是投影。

**定理（用样点精度和时间长度误差认证）。** 对任意 $t\in[t_0,t_1]$，

$$
\|\widehat x(t)-x(t)\|
\le\|\widehat z(t)-z(t)\|
\le K_a\bigl((1-\lambda)E_0+\lambda E_1+
       2a\|d\|\Delta\,\lambda(1-\lambda)\bigr).
$$

**证明。** 法映射逆界给 $\|z_j-z(t_j)\|\le K_a E_j$，且 $\|z(t)-z(t_j)\|\le aK_a\|\beta(t)-\beta(t_j)\|$。将 $\widehat z(t)-z(t)$ 按凸权重拆成两项，再在每项中加入减去对应的真实端点，得到

$$
\begin{aligned}
\|\widehat z(t)-z(t)\|
&\le (1-\lambda)(K_a E_0 + aK_a\|d\|\lambda\Delta)\\
&\quad+\lambda(K_a E_1 + aK_a\|d\|(1-\lambda)\Delta).
\end{aligned}
$$

整理即得方程变量误差；第一项比较是投影非扩张。证毕。

一般无法把随 $\Delta$ 线性缩小的项换成二阶项。例如下面的半轴折点，把两端距离按同一倍数缩小会把插值误差也仅按同倍数缩小。这个界的优点是不需要知道穿过了多少个片区；对不是多面体的 $C$ 或非仿射 $F$ 仍然适用。

## 152.2 另一张证书直接估计整条弦的残差

与上式不同，可以不估计真实轨迹的长度，转而看法映射作用在已知的弦上。写

$$
S(z)=P_Cz-aF(P_Cz),\qquad\Phi_a(z)=z-S(z).
$$

第147章的平方估计和投影非扩张给出 $\|S(z)-S(z')\|\le q_a\|z-z'\|$，对任意 $a>0$ 成立；此处 $q_a$ 可以大于等于1。设 $r_j=\Phi_a(z_j)-a\beta(t_j)$。由于 $a\beta(t)$ 和 $\widehat z(t)$ 都按同样权重线性插值，法映射残差的非线性余项完全来自 $S$：

$$
\Phi_a(\widehat z(t))-a\beta(t)
=(1-\lambda)r_0+\lambda r_1
 +(1-\lambda)\bigl(S(z_0)-S(\widehat z(t))\bigr)
 +\lambda\bigl(S(z_1)-S(\widehat z(t))\bigr).
$$

两条弦距分别为 $\lambda\|z_1-z_0\|$ 和 $(1-\lambda)\|z_1-z_0\|$。用三角不等式和 $S$ 的常数，再由第147章的可行误差界，得到

$$
\|\widehat x(t)-x(t)\|
\le\frac{(1-\lambda)E_0+\lambda E_1+
          2q_a\|z_1-z_0\|\lambda(1-\lambda)}{am}.
$$

若已知向量 $r_j$，也可把前两项换为 $\|(1-\lambda)r_0+\lambda r_1\|$。实际可取本界和第1节上界中较小者。比如 $F(x)=x+b,a=1$ 时 $S(z)=-b$ 为常量，$q_a=0$ 可取，实际整段残差就是端点残差向量的插值。

## 152.3 该在哪些区间跳过加密

若处在[第150章](150_affine_vi_piecewise_affine_parameter_path.md)的多面体仿射设定，且能核实所计算的两个方程端点 $z_0,z_1$ 同在一个闭片区 $Q_i$，整条**计算弦**都在其中。此时 $\Phi_a$ 在弦上仿射，整段真实残差恰为 $(1-\lambda)r_0+\lambda r_1$，所以整段可行误差至多 $\max(E_0,E_1)/(am)$。非零端点误差并不阻碍使用这个判据，但要求核实的是计算弦的端点，不是仅知道某个真实端点在 $Q_i$。若另能认证真实端点都在同一片区，则真实轨迹也是仿射，这时从第1节的证明中可直接删掉时间项。

当片区证据不足时，可只用第1节保证自适应采点终止。给定 $\varepsilon>0$，假设每次求解样点均能认证 $E_j\le\varepsilon/(2K_a)$。对一段区间，先试实际可用的整段误差界；若没有一个通过，二分并复用已算的端点，只在中点求解。为了事先算出不会无限加样，第152.1节给出简便判据：

$$
\sup_{t\in[t_0,t_1]}\|\widehat x(t)-x(t)\|\le
K_a\max(E_0,E_1)+\tfrac12 aK_a\|d\|\Delta .
$$

若 $d=0$，初始整段已经通过；若 $d\ne0$，一旦 $\Delta\le\varepsilon/(aK_a\|d\|)$ 就通过。以长度 $T>0$ 的初始区间为例，令 $k$ 为满足 $2^k\ge aK_a\|d\|T/\varepsilon$ 的最小非负整数；当 $d=0$ 时该定义给 $k=0$。二分深度至多 $k$，完全划分时不同样点总数至多 $2^k+1$。这只在每个样点确能达到给定证书精度的前提下成立，不能从某次求解器返回“已收敛”替代残差上界。

## 152.4 两端残差为零也不能省略折点

取 $C=[0,\infty)$、$F(x)=2x$、$a=1$、$\beta(t)=t$。因为 $P_Cz=\max(z,0)$，

$$
\Phi_1(z)=
\begin{cases}z,&z\le0,\\ 2z,&z\ge0 .\end{cases}
$$

故实际方程解在 $t\le0$ 时为 $z(t)=t$、在 $t\ge0$ 时为 $z(t)=t/2$。在 $[-s,s]$ 上给出两个精确端点，其中 $s>0$；在中点插值为 $\widehat z(0)=(-s+s/2)/2=-s/4$，实际根却是0，方程误差为 $s/4$。此处投影后恰好为0，没有可行误差，但这只是这一个时刻的抵消。

在 $t=s/3$，计算弦经过0，而实际可行解为 $s/6$。于是 $\widehat x(s/3)=0$，可行误差为 $s/6$，等于区间长度 $2s$ 的 $1/12$。让 $s\downarrow0$，即使每个区间的端点都精确，跨活动边界时也不能用与 $s$ 无关的常数把整段误差界成 $O(s^2)$。在同一模型内选择不同的法映射尺度可能使方程轨迹更直，但是否保留可行性的操作仍应是“先对方程变量插值，再投影”，而不是自行把可行端点连起来。

## 习题

<div data-mb-exercise="ch152-ex01">

若实际要交付的是两端可行近似 $\widetilde x_j\in C$ 的线性插值，已知 $\|\widetilde x_j-x(t_j)\|\le\delta_j$，推导一个不使用法映射变量的全段误差界。给出对全段统一的简化上界，并说明是否需要额外投影来保证可行性。

</div>

<div data-mb-exercise="ch152-ex02">

在第152.4节取 $s=1$。求全段最大的方程变量误差、最大的可行误差及其出现时刻，再求实际法映射残差范数的最大值。三者的最大时刻是否相同？

</div>

<div data-mb-exercise="ch152-ex03">

取 $C=[0,\infty)^2$、$F(x)=Ax$，其中 $A=\begin{pmatrix}2&-1\\1&2\end{pmatrix}$，$a=1/2$、$\beta(t)=(2+t,-1)^T$、$0\le t\le1$。选近似端点 $z_0=(1,-9/10)^T,z_1=(3/2,-27/20)^T$。利用它们共享闭片区求整段残差向量和它的最大范数，无需求实际解。

</div>

<div data-mb-exercise="ch152-ex04">

若已知 $aK_a\|d\|=6$、初始区间长度 $T=3$、目标 $\varepsilon=1/5$，每个样点认证 $E_j\le\varepsilon/(2K_a)$。只靠第152.3节的简便判据，算出保证停止的最小二分深度和最坏情况下的样点数。若 $d=0$，答案怎样变？

</div>

<div data-mb-exercise="ch152-ex05">

端点投影可能也不精确。设在 $z_j$ 只算得 $\widetilde x_j$，已知 $\|\widetilde x_j-P_Cz_j\|\le\delta_j$，并计算了 $\widetilde r_j=aF(\widetilde x_j)+z_j-\widetilde x_j-a\beta(t_j)$。给出可代入整段弦残差界的端点精度上界。若最终输出 $\widetilde x(t)$ 距 $P_C\widehat z(t)$ 至多 $\delta_{\rm out}(t)$，如何修改全段误差证书？

</div>

[本章习题解答](SOLUTIONS.md#第一百五十二章)
