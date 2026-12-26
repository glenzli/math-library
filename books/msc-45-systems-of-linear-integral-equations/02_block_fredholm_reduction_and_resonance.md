# 第二章　块 Fredholm 方程怎样消去一个未知量

若两个分量相互耦合，而每次积分都扫过同一个完整区间，就会反复读入整个输入，第一章的有序三角域随之消失。这时，从一个方程中求出第二个分量，再代入第一个方程，可以直接读出两次跨分量传递形成的反馈。在共振处，这个反馈等于恒等作用，解的存在便要由右端在共振方向上的分量决定。

## 2.1 一个可逆的对角块怎样帮助消元

取 $X=C([0,1];\mathbb C)$，用上确界范数。设 $A,B,C,D:X\to X$ 由连续标量核 $a,b,c,d$ 给出。例如 $(Bw)(t)=\int_0^1 b(t,s)w(s)\,ds$，其余同理。每个算子连续且有界，因为核在闭方形上有界且一致连续。给定 $f,g\in X$，考虑

$$
u=f+Au+Bv,\qquad v=g+Cu+Dv. \tag{2.1}
$$

设 $I-D$ 有有界双侧逆 $E$。一个可直接检查的情形是 $\|D\|<1$，因为此时 $\sum_{n=0}^{\infty}D^n$ 按算子范数收敛，左乘或右乘 $I-D$ 后都得到 $I$。一般情况下，可以先解决一个独立的 $I-D$ 方程再用消元。

**定理 2.1（Schur 补与连续核）。** 当 $E=(I-D)^{-1}$ 存在且有界时，令

$$
S=I-A-BEC,\qquad h=f+BEg .
$$

方程 (2.1) 的解和 $Su=h$ 的解由 $v=E(g+Cu)$ 一一对应。$BEC$ 仍是连续核算子，故 $Su=h$ 是一个第二类标量 Fredholm 方程。若 $S$ 还有有界逆，则解满足

$$
\|u\|_\infty\le\|S^{-1}\|\bigl(\|f\|_\infty+\|B\|\|E\|\|g\|_\infty\bigr),\qquad
\|v\|_\infty\le\|E\|\bigl(\|g\|_\infty+\|C\|\|u\|_\infty\bigr).
$$

**证明。** 由第二式得到 $v=E(g+Cu)$，代入第一式便得到 $Su=h$。从该式和这个 $v$ 返回 (2.1)，可分别核对两条等式，故解一一对应。两条估计由这两个解式取范数得到。

为验证连续核，记 $c_s(r)=c(r,s)$。一致连续性给出 $s\mapsto c_s$ 在 $X$ 中连续，因此 $s\mapsto E c_s$ 也连续。对 $w\in X$，写成 $X$ 值积分 $Cw=\int_0^1 c_s w(s)\,ds$。这个积分可由在上确界范数下一致收敛的 Riemann 和定义，因为 $s\mapsto c_s w(s)$ 一致连续且 $X$ 完备，逐点取值便回到 $Cw$ 的定义。$E$ 和 $B$ 有界，作用于 Riemann 和后可以取极限，故

$$
(BECw)(t)=\int_0^1 k(t,s)w(s)\,ds,\qquad
k(t,s)=(B E c_s)(t).
$$

由 $s\mapsto B E c_s$ 在 $X$ 中连续，改变 $s$ 时各 $t$ 上一致连续。固定 $s$ 后改变 $t$，则由 $B E c_s\in X$ 得到连续性。把两次变化相加即可验证 $k$ 联合连续。于是 $S$ 的积分部分的核为 $a+k$。$\square$

## 2.2 一个积分平均怎样产生共振

令 $(Pw)(t)=\bar w$，其中 $\bar w=\int_0^1w(s)\,ds$。这里 $\bar w$ 表示平均值。$P^2=P$，因为常函数的平均等于自身。令 $A=D=0$、$B=\alpha P$、$C=\beta P$，其中 $\alpha,\beta$ 为复数。代入定理得到

$$
(I-\alpha\beta P)u=h,\qquad h=f+\alpha Pg,\qquad v=g+\beta Pu.
$$

写 $u=(u-Pu)+Pu$。第一项的平均为零，第二项为常函数。方程分别要求 $u-Pu=h-Ph$ 和 $(1-\alpha\beta)Pu=Ph$。由此可读出两种行为。

- 若 $\alpha\beta\ne1$，则 $u=h-Ph+(1-\alpha\beta)^{-1}Ph$，再用 $v=g+\beta Pu$ 得唯一解。例如 $f(t)=2t-1$、$g(t)=1$、$\alpha=2$、$\beta=1/4$ 时，$u(t)=2t+3$、$v(t)=2$。
- 若 $\alpha\beta=1$，则可解的充要条件是 $Ph=0$，也就是 $\bar f+\alpha\bar g=0$。条件成立时 $u=h+\kappa$、$v=g+\beta\kappa$，其中 $\kappa$ 为任意常数。取 $\alpha=\beta=1$ 时，$f=1$、$g=0$ 给无解例，$f=g=0$ 给一维齐次解空间。

这些核都是连续常数核。共振已经能在最简单的反馈环中出现，且由同一等式解释无解与不唯一分别发生在哪些右端。

## 2.3 有限秩系统只需解一个矩阵方程

若积分方程含有 $d$ 个分量，写作 $x=f+\mathcal Kx$，其中 $x,f\in C([0,1];\mathbb C^d)$。假设矩阵核可分解为

$$
K(t,s)=\sum_{j=1}^m p_j(t)q_j(s)^*,
$$

其中 $p_j,q_j$ 是连续列向量，$q_j(s)^*$ 表示共轭转置。定义 $U:\mathbb C^m\to C([0,1];\mathbb C^d)$、$V:C([0,1];\mathbb C^d)\to\mathbb C^m$ 为

$$
Uz=\sum_jp_jz_j,\qquad (Vx)_i=\int_0^1 q_i(s)^*x(s)\,ds.
$$

**命题 2.2（有限秩相容条件）。** 令 $M=VU$，其 $(i,j)$ 元为 $\int_0^1 q_i(s)^*p_j(s)\,ds$。则原积分方程的解与

$$
(I_m-M)z=Vf \tag{2.2}
$$

的解一一对应，往返公式为 $x=f+Uz$ 和 $z=Vx$。因此任意右端有唯一解恰当 $I_m-M$ 可逆。若该矩阵奇异，给定 $f$ 时可解恰当 $w^*Vf=0$ 对每个满足 $w^*(I_m-M)=0$ 的列向量 $w$ 成立。

**证明。** 由核分解有 $\mathcal K=UV$。若 $x=f+UVx$，置 $z=Vx$，立刻得到 (2.2) 和 $x=f+Uz$。反过来，若 $z$ 满足 (2.2)，取 $x=f+Uz$ 后有 $Vx=Vf+Mz=z$，代回即得积分方程。这也证明两条解映射互逆，即使给出的秩分解含有多余的 $p_j$ 也一样。

若 $I_m-M$ 奇异，取非零齐次解 $z$，相应的 $x=Uz$ 也非零，因为 $Vx=z$。因此 $f=0$ 就有多个解。对一般右端，有限矩阵的值域是其伴随零空间的正交补，故 (2.2) 的相容条件恰为所列的正交条件。$\square$

## 习题

<div data-mb-exercise="integral-systems-02-01">

**2.1** 用第 2.2 节的平均算子 $P$，设 $A=0$、$B=D=P/2$、$C=P$，右端为 $f(t)=t$、$g(t)=-t$。求 $E$、$S$ 以及所有解。

</div>

<div data-mb-exercise="integral-systems-02-02">

**2.2** 设 $A=0$、$B=C=D=P$。证明 $I-D$ 不可逆，但原方程组对任意 $f,g$ 有唯一解，并写出该解。

</div>

<div data-mb-exercise="integral-systems-02-03">

**2.3** 设 $B$ 的核为 $b(t,r)=t(1+r)$，$C$ 的核为 $c(r,s)=2r(1-s)$，并设 $D=P/2$。求 $B(I-D)^{-1}C$ 的核。

</div>

<div data-mb-exercise="integral-systems-02-04">

**2.4** 对命题 2.2 取 $d=m=2$、$p_1(t)=(1,0)^{\mathsf T}$、$p_2(t)=(0,t)^{\mathsf T}$、$q_1(s)=(1,0)^{\mathsf T}$、$q_2(s)=(1,1)^{\mathsf T}$。求矩阵与一般右端的相容条件。再对 $f(t)=(2t-1,1)^{\mathsf T}$ 写出所有解。

</div>

<div data-mb-exercise="integral-systems-02-05">

**2.5** 设常值矩阵核 $K_\lambda(t,s)=\lambda E_{11}$，$0<\lambda\le1$，$E_{11}$ 将向量投到第一分量。分别取 $f(t)=(t,0)^{\mathsf T}$ 与 $f(t)=(2t-1,0)^{\mathsf T}$。比较 $\lambda\uparrow1$ 时的解，并说明两个右端在 $\lambda=1$ 时是否相容。

</div>
