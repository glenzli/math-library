# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 由定义 1.2，
$$
dE=\left(T^2+\frac1V\right)dV+2VT\,dT.
$$
路径光滑且各点坐标为正，因而可用命题 1.4。起点是 $(1,2)$，终点是 $(2,1)$，所以
$$
\int_\gamma dE=E(2,1)-E(1,2)=(2+\ln 2)-4=\ln 2-2.
$$
直接计算时，$v'(t)=1$、$\tau'(t)=-1$。按定义 1.3，
$$
\begin{aligned}
\int_\gamma dE
&=\int_0^1 \left((2-t)^2+\frac{1}{1+t}-2(1+t)(2-t)\right)\,dt\\
&=\int_0^1 \left(3t^2-6t+\frac{1}{1+t}\right)\,dt\\
&=\bigl[t^3-3t^2+\ln(1+t)\bigr]_0^1=\ln 2-2.
\end{aligned}
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 取 $\gamma$ 的一个分段 $a=t_0<\cdots<t_m=b$。对反向路径，把分点取为 $a+b-t_m,\ldots,a+b-t_0$，按此顺序递增。$\bar\gamma$ 是原路径与连续仿射映射的复合，因而连续。在每个反向小区间上，它是原来一段 $C^1$ 路径与仿射映射的复合，导数也连续延伸到该段两端。因此 $\bar\gamma$ 是定义 1.3 中的分段 $C^1$ 路径。

在原路径第 $j$ 段上记 $g(s)=\omega_{\gamma(s)}(\gamma'(s))$。令 $s=a+b-t$，则在对应的反向段内部有 $\bar\gamma'(t)=-\gamma'(s)$。由一形式对方向的线性性，反向段的被积函数是 $-g(a+b-t)$。用一元定积分换元，
$$
\int_{a+b-t_j}^{a+b-t_{j-1}}-g(a+b-t)\,dt
=\int_{t_j}^{t_{j-1}}g(s)\,ds
=-\int_{t_{j-1}}^{t_j}g(s)\,ds.
$$
依定义 1.3 将各段相加，得到 $\int_{\bar\gamma}\omega=-\int_\gamma\omega$。

题给折线的两条竖段不贡献功。在 $T=2$ 处，横段从 $V=1$ 到 $V=3$；在 $T=1$ 处，横段从 $V=3$ 回到 $V=1$。用例题 1.7 的横段公式，总功是
$$
2\kappa\ln 3+\kappa\ln(1/3)=\kappa\ln 3.
$$
沿反向路径的功是 $-\kappa\ln 3$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 若 $f(T)=c$ 对所有 $T>0$ 成立，令 $F(V,T)=cV$。由定义 1.2，$dF=c\,dV=f(T)\,dV$，所以所给形式恰当。

反过来，假设所给形式恰当。任取 $S,T>0$，从 $(1,S)$ 到 $(2,T)$，一条路径先横后竖，另一条先竖后横，每段均作仿射插值。按定义 1.3，竖段的贡献均为零。两条横段分别位于温度 $S$ 和温度 $T$，体积都从 $1$ 增到 $2$，所以两条路径的积分分别是 $f(S)(2-1)$ 和 $f(T)(2-1)$。恰当性允许使用命题 1.4，故 $f(S)=f(T)$。因为 $S,T$ 是任意正数，$f$ 在整个 $(0,\infty)$ 上为常值。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 若所给形式恰当，取它的一个原函数 $F$。由定义 1.2，
$$
\partial_V F(V,T)=\frac{\kappa T}{V},\qquad
\partial_T F(V,T)=R(V,T).
$$
固定任意 $T>0$。在体积坐标上，从 $1$ 积到任意 $V>0$，一元微积分基本定理给出
$$
F(V,T)-F(1,T)=\int_1^V\frac{\kappa T}{u}\,du=\kappa T\ln V.
$$
令 $C(T)=F(1,T)$，它是光滑函数。对 $F(V,T)=\kappa T\ln V+C(T)$ 求温度偏导，得到 $R(V,T)=\kappa\ln V+C'(T)$，所以必要条件成立，可取 $h=C'$。

反过来，若 $R(V,T)=\kappa\ln V+h(T)$，令
$$
F(V,T)=\kappa T\ln V+\int_1^T h(s)\,ds.
$$
由一元微积分基本定理和 $h$ 的光滑性，$F$ 光滑，而且
$$
\partial_V F=\frac{\kappa T}{V},\qquad
\partial_T F=\kappa\ln V+h(T)=R.
$$
定义 1.2 因此给出所需的恰当性。

最后，前面的必要性证明表明，任意两个原函数都可写成 $\kappa T\ln V+C_i(T)$，其中 $i=1,2$。由于它们的温度偏导都等于 $R$，有 $C_1'(T)=C_2'(T)$ 对所有 $T>0$ 成立。在任意两个正温度之间积分，得到 $C_1-C_2$ 在这两个温度处的值相同。因此两个原函数在整个 $U$ 上相差一个常数。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 记先改 $V$ 的路径为 $\gamma_V$，先改 $T$ 的路径为 $\gamma_T$。两者端点相同，内能变化都是
$$
\Delta E=E(2,1)-E(1,2)=c-2c=-c.
$$
路径 $\gamma_V$ 在 $T=2$ 时把体积从 $1$ 增到 $2$；路径 $\gamma_T$ 则在 $T=1$ 时作同样的体积变化。由例题 1.7，竖段不贡献功，因此
$$
W[\gamma_V]=2\kappa\ln 2,\qquad W[\gamma_T]=\kappa\ln 2.
$$
按模型输入 1.10，$Q=\Delta E+W$，所以
$$
Q[\gamma_V]=2\kappa\ln 2-c,\qquad
Q[\gamma_T]=\kappa\ln 2-c.
$$
由于 $\kappa\ln 2>0$，总有 $Q[\gamma_V]>Q[\gamma_T]$。要使两者异号，只能让 $\gamma_V$ 净吸热而 $\gamma_T$ 净放热，即要求
$$
\kappa\ln 2<c<2\kappa\ln 2.
$$
在下边界 $c=\kappa\ln 2$，$\gamma_T$ 的净热量为零，$\gamma_V$ 仍净吸热。在上边界 $c=2\kappa\ln 2$，$\gamma_V$ 的净热量为零，$\gamma_T$ 已净放热。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 两个系数在 $\mathbb R^2$ 上都是 $C^1$ 的，且
$$
M_y(x,y)=xe^y=N_x(x,y).
$$
由定理 2.4，$\omega$ 恰当。以 $(1,0)$ 为基点，在式 (2.1) 中取 $c=0$，得
$$
\begin{aligned}
F(x,y)
&=\int_1^x(s+\sin s)\,ds
+\int_0^y\left(\tfrac12 x^2e^t+3t^2\right)\,dt\\
&=\tfrac12 x^2e^y-\cos x+y^3+\cos 1-\tfrac12.
\end{aligned}
$$
这个函数满足 $F(1,0)=0$。题目给出的终点是 $(1,0)$，初点是 $(0,1)$。由命题 2.2，积分为
$$
F(1,0)-F(0,1)=\tfrac12-\cos 1.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 若 $\omega$ 恰当，任一所述矩形的边界都可用连续、分段 $C^1$ 的闭合路径参数化。命题 2.2 给出其积分为零。

反过来，设所有这样的边界积分都为零。任取 $(x,y)\in R$。由于 $R$ 是开集，可取充分小的 $h,k>0$，使 $Q=[x,x+h]\times[y,y+k]\subset R$。沿底边向右，再沿右边向上，依次绕完四条边，得到
$$
0=\int_y^{y+k}\bigl[N(x+h,t)-N(x,t)\bigr]\,dt
-\int_x^{x+h}\bigl[M(s,y+k)-M(s,y)\bigr]\,ds.
$$
用一元微积分基本定理展开方括号中的差，再除以 $hk$，得
$$
\frac1{hk}\int_y^{y+k}\int_x^{x+h}N_x(s,t)\,ds\,dt
=\frac1{hk}\int_x^{x+h}\int_y^{y+k}M_y(s,t)\,dt\,ds.
$$
当 $h,k$ 都趋于零时，$Q$ 内的点都趋近于 $(x,y)$。左边与 $N_x(x,y)$ 的差不超过 $Q$ 上 $|N_x(s,t)-N_x(x,y)|$ 的最大值，由连续性知该差趋于零。对右边同样使用 $M_y$ 的连续性，得到极限 $M_y(x,y)$。因此 $N_x=M_y$ 在 $R$ 上逐点成立，由定理 2.4，$\omega$ 恰当。

只检查对称的矩形则不够。对 $\omega=x^2\,dy$，水平边不贡献积分，竖边上的系数都等于 $a^2$，而两边积分方向相反，所以这类边界积分都为零。但 $M_y=0$、$N_x=2x$，并非处处相等，故 $\omega$ 在 $\mathbb R^2$ 上不恰当。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** $F$ 在原点以外光滑。在两条坐标轴上 $F$ 恒为零，所以按偏导的定义，$F_x(0,0)=F_y(0,0)=0$。在原点以外，记 $q=(x^2-y^2)/(x^2+y^2)$，求导得到
$$
M=y\left(q+\frac{4x^2y^2}{(x^2+y^2)^2}\right),
\qquad
N=x\left(q-\frac{4x^2y^2}{(x^2+y^2)^2}\right).
$$
因为 $|q|\le1$，且 $4x^2y^2\le(x^2+y^2)^2$，所以 $|M|\le2|y|$、$|N|\le2|x|$。两者在趋近原点时都趋于零，与原点的偏导值一致。因此两个一阶偏导在全平面上连续，$F\in C^1(\mathbb R^2)$。

沿纵轴有 $M(0,y)=-y$，沿横轴有 $N(x,0)=x$，两式也包括原点。于是
$$
M_y(0,0)=-1,\qquad N_x(0,0)=1.
$$
但对 $x\ne0$，从 $M$ 的公式在 $y=0$ 处取差商可得 $M_y(x,0)=1$；对 $y\ne0$，从 $N$ 的公式在 $x=0$ 处取差商可得 $N_x(0,y)=-1$。因此这两个偏导都不在原点连续。虽然 $M\,dx+N\,dy=dF$，它的系数并不满足定理 2.4 的 $C^1$ 假设。这个例子说明，仅知道两个交叉偏导存在，并不足以保证它们可以交换。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 若有所求的内能，由命题 2.7，必须有
$$
p_S=-T_V=\frac{2S}{V^2}+e^{-V}.
$$
固定 $V>0$，沿 $S$ 从 $1$ 积分到给定的 $S>0$。由一元微积分基本定理和给定的压强值，
$$
\begin{aligned}
p(S,V)
&=p(1,V)+\int_1^S\left(\frac{2s}{V^2}+e^{-V}\right)\,ds\\
&=\frac{S^2}{V^2}+Se^{-V}.
\end{aligned}
$$
因此只有这一个候选压强。它属于 $C^1(R)$，并与 $T$ 满足相容关系，所以定理 2.4 保证有 $C^2$ 势函数。具体来说，从 $U_S=T$ 积分可写成
$$
U(S,V)=\frac{S^2}{V}+Se^{-V}+A(V).
$$
对 $V$ 求偏导，再用 $U_V=-p$，得 $A'(V)=0$。由于 $V$ 取遍同一个区间 $(0,\infty)$，$A$ 为常数。条件 $U(1,1)=0$ 给出
$$
U(S,V)=\frac{S^2}{V}+Se^{-V}-1-e^{-1}.
$$
直接求导也可核对其两个系数正好为 $T$ 和 $-p$。

这个压强在 $S=2$ 时为 $4/V^2+2e^{-V}$，对每个 $V>0$ 都与新增要求相差 $e^{-V}$。已满足第一条压强数据的候选函数是唯一的，因此两条数据不能同时相容。

</div>
