# 第二章　把一次冲激变成整个方程的响应算子

给衰减方程 $u'+u=f$ 一个集中在零点的单位冲激。如果要求输入之前没有响应，那么在 $x<0$ 应有 $u=0$，在 $x>0$ 应有 $u=e^{-x}$；这两个片段在原点接上时有一个跳跃。若只在两侧做普通求导，方程右端仍然是零，冲激便从计算里消失了。分布导数恰好保留跳跃，上一章的卷积则能把这份冲激响应推广到并非一个冲激的输入。

## 带跳跃的核为什么产生一个冲激

设 $a\in\mathbb R$，记 $P_a=D-a$，其中 $D$ 为分布导数。令 $H_a$ 是局部可积函数 $1_{(0,\infty)}(x)e^{ax}$ 定义的分布，
$$
H_a[\varphi]=\int_0^\infty e^{ax}\varphi(x)\,dx.
$$
每个测试窗有有限右端，因此即使 $a>0$，积分仍然有限。$H_a$ 在负半轴为零，在任何与正半轴相交的非空开区间上可由非负测试得到正值；其支撑为 $[0,\infty)$。

**命题 2.1（一阶冲激响应）。** 对每个实参数 $a$，$P_aH_a=\delta_0$。

**证明。** 对任意 $\varphi\in\mathcal D(\mathbb R)$，有
$$
(P_aH_a)[\varphi]
=-\int_0^\infty e^{ax}\big(\varphi'(x)+a\varphi(x)\big)\,dx
=-[e^{ax}\varphi(x)]_{0}^{\infty}=\varphi(0).
$$
上端为零是由于 $\varphi$ 紧支撑；下端产生的正号正是该核在原点向右跳跃的量。$\square$

## 用响应核逐个处理右支撑的输入

称一个分布为**右支撑**，若其支撑包含在某个 $[b,\infty)$，$b\in\mathbb R$ 可以随分布改变。这个条件并不限制分布的阶数，也不意味着它的支撑有界。上一章证明，两份这样的支撑之间的加法为真映射。由求导恒等式，若 $T$ 右支撑，$P_a(H_a*T)=(P_aH_a)*T=\delta_0*T=T$，并且核的支撑包含关系表明若输入在 $b$ 左侧为零，输出也如此。

**定理 2.2（右支撑解的存在唯一性）。** 若 $T\in\mathcal D'(\mathbb R)$ 且 $\operatorname{supp}T\subseteq[b,\infty)$，则 $P_aU=T$ 恰有一个右支撑解 $U=H_a*T$，且 $\operatorname{supp}U\subseteq[b,\infty)$。

**证明。** 上述卷积构造给出存在性及支撑估计。对唯一性，先证明若 $DW=0$，则 $W[\varphi]=c\int\varphi$。固定测试 $\eta$ 满足 $\int\eta=1$，令 $g=\varphi-(\int\varphi)\eta$。因为 $g$ 总积分为零，$\psi(x)=\int_{-\infty}^x g(t)\,dt$ 在测试窗两端都等于零，且光滑，故为测试函数。由 $g=\psi'$ 与 $DW=0$ 得 $W[g]=0$，所求公式成立，且 $c=W[\eta]$。

对光滑函数 $q$，定义 $(qV)[\varphi]=V[q\varphi]$，并用测试函数的乘积法则得到 $D(qV)=q\,DV+q'V$：右边作用在 $\varphi$ 时等于 $-V[(q\varphi)']+V[q'\varphi]=-V[q\varphi']$。若两个右支撑解的差为 $V$，则 $P_aV=0$，故 $D(e^{-ax}V)=0$。于是 $e^{-ax}V$ 是常数分布。它又是右支撑，因为乘光滑函数不增大支撑。非零常数分布在任意非空开区间上都有非零读数，故此处常数只能为零。乘回 $e^{ax}$ 得 $V=0$。$\square$

例如将输入取成 $f=1_{(c,d)}$，其中 $c<d$。对每个 $x$，$H_a*f$ 的普通函数代表为
$$
u(x)=
\begin{cases}
0, & x\le c,\\
\int_c^x e^{a(x-y)}\,dy, & c<x<d,\\
\int_c^d e^{a(x-y)}\,dy, & x\ge d.
\end{cases}
$$
确实，对任一有限的输出测试窗，限制 $y\in[c,d]$ 且 $x-y\ge0$ 把冲激核的参数也限制在有界区间。两个因子在所用紧矩形内有界，可应用 Fubini 和线性换元，把配对写为 $u$ 的积分。对 $a=-1,c=0,d=1$，中段是 $1-e^{-x}$，末段是 $e^{-(x-1)}-e^{-x}$。两处连接值一致，所以边界处没有附加冲激；方程在边界外的普通计算与分布解完全相容。

## 两个一阶因子的组合

设 $a,b\in\mathbb R$，取 $K_{a,b}=H_a*H_b$。对 $x>0$，普通积分卷积的区间是 $0<y<x$，和上面的有界窗口 Fubini 论证一样给出
$$
K_{a,b}(x)
=1_{(0,\infty)}(x)
\begin{cases}
\dfrac{e^{ax}-e^{bx}}{a-b}, & a\ne b,\\[4pt]
xe^{ax}, & a=b.
\end{cases}
$$
具体来说，积分 $\int_0^x e^{ay}e^{b(x-y)}\,dy$ 在不同根时先提出 $e^{bx}$ 再积 $e^{(a-b)y}$；重根时被积函数关于 $y$ 为常数 $e^{ax}$。这个计算产生的是局部可积函数的分布。由第一章的求导恒等式及命题 2.1，$P_aK_{a,b}=H_b$，再作用 $P_b$ 得 $\delta_0$。

**推论 2.3（二阶因果核）。** 对右支撑 $T$，$P_bP_aU=T$ 恰有一个右支撑解 $U=K_{a,b}*T$。

**证明。** $K_{a,b}$ 右支撑，所以卷积有定义；将两次微分移到核上得到 $\delta_0*T=T$。若 $V$ 是两个右支撑解的差，$P_aV$ 仍右支撑，且 $P_b(P_aV)=0$。先由定理 2.2 的唯一性得 $P_aV=0$，再应用同一定理得 $V=0$。$\square$

重根时的额外因子 $x$ 不是在两个不同根的公式中直接把分母置零，而是同一有限积分的另一种计算。因果核的唯一性也没有依赖把卷积的结合律推广到任意分布；唯一性来自右支撑条件，以及一阶齐次方程没有非零的右支撑解。

## 习题

<div data-mb-exercise="causal-convolution-shifted-impulse">

**2.1** 对 $c\in\mathbb R$，求 $P_aU=\delta_c$ 的右支撑解，并指出支撑。

</div>

<div data-mb-exercise="causal-convolution-differentiated-impulse">

**2.2** 求 $P_aU=\delta'_0$ 的右支撑解。把答案写成普通局部可积项和点冲激的和。

</div>

<div data-mb-exercise="causal-convolution-repeated-step">

**2.3** 求 $(D-a)^2 U=1_{(0,\infty)}$ 的右支撑解，分别写出 $a=0$ 与 $a\ne0$ 时的普通函数代表。

</div>

<div data-mb-exercise="causal-convolution-advanced">

**2.4** 令 $G_a$ 由 $-e^{ax}1_{(-\infty,0)}(x)$ 定义。证明 $P_a G_a=\delta_0$，计算 $H_a-G_a$，并说明取消右支撑限制会怎样改变唯一性。

</div>

<div data-mb-exercise="causal-convolution-discrete-train">

**2.5** 对任意实数列 $(c_n)_{n\ge0}$，令 $T=\sum_{n\ge0}c_n\delta_n$。不假设 $c_n$ 有界，写出 $P_aU=T$ 的右支撑解在有限区间上的普通函数代表，说明这个公式为什么定义一个分布。

</div>
