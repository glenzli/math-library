# 第三百零八章 标量 Milstein：Itô–Taylor 余项与强一阶误差传播

Euler–Maruyama 把随机扩散系数固定在每步左端，而扩散系数随随机状态的变化通常也是平方根步长量级。当这个变化再和布朗增量相乘，就会产生不能忽略的步长量级随机修正。Milstein 方法的想法并不是给确定性 Euler 再加一个普通二阶时间项，而是从 Itô 公式读出这个随机二重积分。本章对一维状态、一维布朗噪声建立显式 Milstein 公式，并通过条件均值和条件均方两个不同的局部缺陷尺度证明强一阶收敛。

## 308.1 二重随机积分及算法构造

考虑第307章的标量 Itô 方程。以下假设 $f,g$ 都是二次连续可微函数，且函数值及一、二阶导数在整个实线上有界（为简化严格误差证明而采用的充分条件）。记 $c(x)=g(x)g'(x)$；此函数及其导数有界，因此它是全局 Lipschitz 的。记生成算子和扩散方向算子为

$$
\mathcal L_0v=fv'+\tfrac12g^2v'',\qquad
\mathcal L_1v=gv'.
$$

对从 $X_t=x$ 出发的真实解，Itô 公式展开 $g(X_s)$：

$$
g(X_s)=g(x)+\int_t^s\mathcal L_0g(X_r)\,\mathrm dr
+\int_t^s c(X_r)\,\mathrm dW_r.
$$

把最后一个积分中的 $c(X_r)$ 冻结为 $c(x)$，代入真实解的扩散积分，得到修正项 $c(x)\int_t^{t+h}(W_s-W_t)\,\mathrm dW_s$。对 $(W_s-W_t)^2$ 应用 Itô 公式，

$$
\int_t^{t+h}(W_s-W_t)\,\mathrm dW_s
=\tfrac12[(W_{t+h}-W_t)^2-h].
$$

因此标量 Milstein 更新为

$$
\boxed{
Y_{n+1}=Y_n+hf(Y_n)+g(Y_n)\Delta W_n+
\tfrac12 c(Y_n)[(\Delta W_n)^2-h].
}
$$

当 $g$ 为常函数时修正项为零，回到 Euler–Maruyama。对于一般多维噪声，交叉二重 Itô 积分可能涉及不同布朗运动分量的非交换性和 Lévy 面积，不能直接将此一维公式逐分量套用到所有多维方程。

## 308.2 条件局部状态缺陷的两种尺度

用 $P_h(x,\Delta W)$ 表示上述一步公式，定义真实起点处的缺陷 $R=X_{t+h}-P_h(X_t,\Delta W)$。以下所有条件期望均针对 $\mathcal F_t$。用 $B_f,B_g$ 表示 $\sup|f|,\sup|g|$，分别用 $L_f,L_g,L_c$ 表示 $f,g,c$ 的全局 Lipschitz 常数，且记 $A_f=\sup|\mathcal L_0 f|$、$A_g=\sup|\mathcal L_0 g|$。上述光滑有界假设保证它们有限。

先由积分方程、Cauchy–Schwarz 和条件 Itô 等距得到 $s\in[0,h]$、$h\le1$ 时

$$
\mathbb E[|X_{t+s}-X_t|^2\mid\mathcal F_t]
\le2B_f^2s^2+2B_g^2 s\le Ds,\quad
D=2(B_f^2+B_g^2).
$$

把缺陷分成漂移部分 $R_f$ 与扩散部分 $R_g$：

$$
\begin{aligned}
R_f&=\int_t^{t+h}(f(X_s)-f(X_t))\,\mathrm ds,\\
R_g&=\int_t^{t+h}\left[g(X_s)-g(X_t)-c(X_t)(W_s-W_t)\right]\,\mathrm dW_s.
\end{aligned}
$$

再用 Itô 公式对 $f(X_s)$ 展开，并对过去信息条件化。随机积分的条件均值为零，因此

$$
|\mathbb E[R_f\mid\mathcal F_t]|\le A_fh^2/2,\qquad
\mathbb E[R_g\mid\mathcal F_t]=0.
$$

同时普通积分的二阶估计为

$$
\mathbb E[R_f^2\mid\mathcal F_t]\le
hL_f^2\int_0^h Ds\,\mathrm ds=\tfrac12L_f^2D h^3.
$$

对 $R_g$ 的被积函数由第308.1节可知，它是 $\int_t^s\mathcal L_0g(X_r)\,\mathrm dr$ 加上 $\int_t^s(c(X_r)-c(X_t))\,\mathrm dW_r$。故其条件二阶矩不超过

$$
2A_g^2(s-t)^2+2L_c^2\int_t^s D(r-t)\,\mathrm dr
=(2A_g^2+L_c^2D)(s-t)^2.
$$

再次使用条件 Itô 等距并对 $s$ 积分，得到 $\mathbb E[R_g^2\mid\mathcal F_t]\le(2A_g^2+L_c^2D)h^3/3$。综合这些估计，有两个明确的局部误差证书：

$$
\boxed{
|\mathbb E[R\mid\mathcal F_t]|\le C_1 h^2,\qquad
\mathbb E[R^2\mid\mathcal F_t]\le C_2h^3,
}
$$

$$
C_1=A_f/2,\qquad C_2=L_f^2D+\tfrac23(2A_g^2+L_c^2D).
$$

这两个界的来源不同。条件平均缺陷为二阶，而局部均方根缺陷是 $O(h^{3/2})$；后面必须同时使用，才不会因粗略地叠加局部均方根误差而丢失全局精度。

## 308.3 同一步布朗增量的扰动传播

令两个初始状态 $x,y$ 对 $\mathcal F_t$ 可测，记 $\delta=x-y$。在同一增量 $\Delta W$ 下比较一步映射的差，

$$
P_h(x,\Delta W)-P_h(y,\Delta W)=a+b,
$$

其中 $a=\delta+h(f(x)-f(y))$ 是过去信息可测部分，而

$$
b=(g(x)-g(y))\Delta W+
\tfrac12(c(x)-c(y))[(\Delta W)^2-h].
$$

正态增量的矩给出 $\mathbb E[b\mid\mathcal F_t]=0$。因 $\mathbb E[(\Delta W)^3]=0$，$\mathbb E[((\Delta W)^2-h)^2]=2h^2$，可精确计算

$$
\mathbb E[b^2\mid\mathcal F_t]
=h(g(x)-g(y))^2+\tfrac12 h^2(c(x)-c(y))^2
\le \eta h\delta^2,
$$

取 $\eta=L_g^2+L_c^2/2$，使用 $h\le1$。于是一步差的条件二阶矩不超过 $(1+C_s h)\delta^2$，其中 $C_s=2L_f+L_f^2+\eta$。

比较精确轨道和数值状态：$\delta_n=X_{t_n}-Y_n$，误差下一步是 $a_n+b_n+R_n$（真实步骤与数值步骤之差中 $R_n$ 仍是在真实起点的局部缺陷）。这些量共享增量，不能把 $b_n$ 和 $R_n$ 假定独立。但上一节两个缺陷条件允许直接控制交叉项，

$$
\begin{aligned}
2|\mathbb E[a_nR_n\mid\mathcal F_{t_n}]|
&\le2(1+L_f)C_1 h^2|\delta_n|,\\
2|\mathbb E[b_nR_n\mid\mathcal F_{t_n}]|
&\le2\sqrt{\eta C_2}h^2|\delta_n|.
\end{aligned}
$$

第一行用条件均值及 $a_n$ 的过去可测性，第二行用条件 Cauchy–Schwarz。取 $Q=(1+L_f)C_1+\sqrt{\eta C_2}$，用 $2Qh^2|\delta_n|\le h\delta_n^2+Q^2h^3$。最终取期望得到

$$
\mathbb E|\delta_{n+1}|^2\le
(1+(C_s+1)h)\mathbb E|\delta_n|^2+(C_2+Q^2)h^3.
$$

在 $Y_0=X_0,T=Nh$ 时，离散 Grönwall 不等式给出

$$
\boxed{\mathbb E|X_T-Y_N|^2
\le e^{(C_s+1)T}(C_2+Q^2)Th^2.}
$$

这证明了固定时间强一阶精度。局部缺陷两个尺度的作用由交叉项估计清楚显示：强误差既不是纯粹的逐路径范数累积，也不能无依据地假设每步所有误差独立。

## 308.4 几何布朗运动的精确对照

虽然几何布朗运动的 $g(x)=\sigma x$ 不满足本章为简化证明所采用的全局有界函数假设，但可以直接计算其 Milstein 的均方误差。设 $\mathrm dX_t=\sigma X_t\,\mathrm dW_t$，$x_0\ne0$ 为确定初值，

$$
Y_{n+1}=Y_n\left[1+\sigma\Delta W_n+
\tfrac12\sigma^2((\Delta W_n)^2-h)\right].
$$

设 $\zeta\sim N(0,h)$，$U=1+\sigma\zeta+\frac12\sigma^2(\zeta^2-h)$，$V=e^{\sigma\zeta-\sigma^2h/2}$。正态矩公式与矩母函数导数给出

$$
\mathbb E U^2=1+\sigma^2h+\tfrac12\sigma^4 h^2,\qquad
\mathbb E V^2=e^{\sigma^2h},\qquad
\mathbb E UV=1+\sigma^2h+\tfrac12\sigma^4h^2.
$$

独立的各步增量、真解与数值解的同噪声耦合给

$$
\mathbb E|X_T-Y_N|^2=
x_0^2\left[e^{\sigma^2T}-
(1+\sigma^2h+\tfrac12\sigma^4h^2)^N\right].
$$

当 $h\to0$、$T=Nh$ 不变时，由 $\log(1+a+a^2/2)=a-a^3/6+O(a^4)$（$a=\sigma^2h$），得

$$
\mathbb E|X_T-Y_N|^2=
\frac{x_0^2 e^{\sigma^2T}\sigma^6 T}{6}h^2+O(h^3).
$$

此例明确显示随机修正使第307章 Euler–Maruyama 的均方根半阶误差提升至一阶。这个计算是针对特定模型的精确推导，不能仅凭边界例子的成功就取消前面一般定理的光滑性和矩控制假设。

## 习题

<div data-mb-exercise="ch308-ex01">

由布朗运动的 Itô 公式严格证明 $\int_t^{t+h}(W_s-W_t)\,\mathrm dW_s=\frac12[(\Delta W)^2-h]$，然后计算这一随机变量的均值和方差。

</div>

<div data-mb-exercise="ch308-ex02">

取 $f=0,g(x)=x$，初始状态 $Y_0=2$，步长 $h=0.1$，某次布朗增量恰取 $0.2$。分别计算 Euler–Maruyama、Milstein 及同一增量下几何布朗运动真实的一步输出。

</div>

<div data-mb-exercise="ch308-ex03">

在第308.2节条件下，假设 $B_f=1,B_g=2,L_f=1,L_c=2,A_f=3,A_g=1$。计算 $D,C_1,C_2$，对 $h=0.01$ 给出条件平均缺陷与条件均方缺陷上界。

</div>

<div data-mb-exercise="ch308-ex04">

给定 $h=0.1$、两个起点的差 $\delta=1$、漂移差 $2$、扩散差 $3$、$c$ 的差 $4$。精确计算两个 Milstein 更新值之差的条件期望与条件二阶矩，解释两个噪声修正项为何没有交叉均值项。

</div>

<div data-mb-exercise="ch308-ex05">

无漂移几何布朗运动取 $x_0=1$、$\sigma=1$、$T=1$、$h=1/2$。计算 Milstein 的精确均方误差，与 Euler–Maruyama 的误差比较，并求 Milstein 的均方误差除以 $h^2$ 在固定终止时间下的极限。

</div>

[本章习题解答](SOLUTIONS.md#第三百零八章)
