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

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1　题解。** 给定压强的温度偏导为 $\kappa/V$。定理 3.2 给出 $E_V=T(\kappa/V)-p=a/V^2$。再用定容热容 $C=E_T$，沿两个坐标积分，得到
$$
E(T,V)-E(T_0,V_0)=C(T-T_0)+a(1/V_0-1/V).
$$
因此 $dE+p\,dV=C\,dT+(\kappa T/V)\,dV$：内能微分的 $a/V^2$ 正好抵消压强中的 $-a/V^2$。除以 $T$ 再积分，
$$
S(T,V)-S(T_0,V_0)=C\log(T/T_0)+\kappa\log(V/V_0).
$$
附加压强项改变了内能和体积功，但在这种相容模型里没有改变熵差。计算仅在题给的状态矩形内用到，不必将该压强假设延伸到其他状态。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2　题解。** 对理想气体，$E$ 只依赖温度。定容热容给出 $u'=C_0+\nu T$，故
$$
E-E_0=C_0(T-T_0)+\tfrac{\nu}{2}(T^2-T_0^2).
$$
再由命题 3.3，
$$
S-S_0=C_0\log(T/T_0)+\nu(T-T_0)+\kappa\log(V/V_0).
$$
因为沿可逆支路的热量变化率是 $T$ 乘熵变化率，$T>0$ 使可逆绝热等价于恒熵（与命题 3.4 的证明相同，并不依赖热容恒定）。于是隐式方程为
$$
C_0\log(T/T_0)+\nu(T-T_0)=-\kappa\log(V/V_0).
$$
左边的温度导数是 $C_0/T+\nu>0$，连续严格递增，并在 $T\downarrow0$、$T\uparrow\infty$ 分别趋于 $-\infty,+\infty$。因此对每个有限正 $V$ 对应唯一有限正温度；增大 $V$ 会令右边严格下降，解 $T$ 也严格下降。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3　题解。** 令 $R=V_2/V_1>1$。等温段能量差为零，热等于体积功。定容段体积功为零，热等于内能差。所以依次有
$$
Q_1=\kappa T_H\log R,\quad Q_2=C(T_L-T_H),\quad
Q_3=-\kappa T_L\log R,\quad Q_4=C(T_H-T_L).
$$
其和为 $\kappa(T_H-T_L)\log R>0$。整个循环内能回到原值，故净作功也等于这个正数；它也是两个等温功的和。将各段热一形式除以沿途温度再积分，各段依次给出
$$
\kappa\log R,\quad C\log(T_L/T_H),\quad
-\kappa\log R,\quad C\log(T_H/T_L).
$$
四者和为零，正好等于回到原状态的熵差。定容段温度在变，不能把该段热量除以某个端点温度来得到这个积分。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4　题解。** $C=\kappa$ 时，绝热线给出 $T_1=T_0/2$，且指数 $\gamma=2$，故 $p_1=p_0/4$。由命题 3.4，
$$
W_{\mathrm{ad}}=C(T_0-T_1)=\kappa T_0/2.
$$
等温支路末温是 $T_0$，末压是 $p_0/2$，故等温末压高于绝热末压。等温功 $W_{\mathrm{iso}}=\kappa T_0\log2$。因 $1/x>1/2$ 对 $1\le x<2$ 成立，积分得到 $\log2>1/2$，所以等温支路的功也更大。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5　题解。** 在 $T,V$ 坐标中，乘上因子得到
$$
f(T)\delta Q_{\mathrm{rev}}=Cf(T)\,dT+\frac{\kappa T f(T)}V\,dV .
$$
第一个系数的体积偏导为零，第二个系数的温度偏导为 $\kappa(Tf'(T)+f(T))/V$。由开矩形上的恰当性判据，这个一形式恰当当且仅当 $(Tf(T))'=0$，亦即 $f(T)=A/T$，其中 $A$ 是任意实常数；若还要求因子严格正，则 $A>0$。反过来，这时一形式就是 $A\,dS$。

给定题中的 $g$，取原函数 $B(s)=\int_0^s g(t)\,\mathrm dt$。链式法则给出 $d(B\circ S)=g(S)\,dS=(g(S)/T)\delta Q_{\mathrm{rev}}$，故它也是恰当一形式。一般的 $g(S(T,V))/T$ 依赖 $V$，例如 $g(s)=s$ 时熵中的 $\kappa\log(V/V_0)$ 不能消掉，所以没有违反前一部分对只依赖 $T$ 的因子的刻画。恰当性本身不负责决定物理熵与温标的归一方式。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1　题解。** 求导有
$$
T=5+2x+y,\qquad p=5-x-3y,\qquad
a=2,\ b=1,\ c=3,\ D_U=5.
$$
由于 $x,y\in(-1,1)$，所以 $T>2$、$p>1$；并且 $a,D_U>0$，满足所需稳定性。参考点 $x=y=0$ 处，$T=5,V=1$，用定理 4.3 得
$$
C_V=5/2,\qquad C_p=3,\qquad \alpha=-1/5,\qquad \chi_T=2/5.
$$
求 $(6,4)$ 的状态就是解 $2x+y=1$、$x+3y=1$，得 $x=2/5,\ y=1/5$，即 $(S,V)=(7/5,6/5)$，确在域内。该点的内能为 $1+(8+4+3)/50=13/10$，因此
$$
G(6,4)=13/10-6(7/5)+4(6/5)=-23/10.
$$
由定理 4.2，这个驻点给出唯一最小值。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2　题解。** $T=u'(S)>0$，而
$$
p=A\eta V^{-\eta-1}>0,\quad a=u''(S)>0,\quad b=0,\quad
c=A\eta(\eta+1)V^{-\eta-2}>0,
$$
故 $D_U=ac>0$。$\chi_T=a/(VD_U)=1/(Vc)=1/[(\eta+1)p]$。由 $b=0$，$\alpha=0$、$C_p-C_V=0$。物理量上，固定 $p$ 就固定了 $V=(A\eta/p)^{1/(\eta+1)}$，而可以通过改变 $S$ 来改变 $T=u'(S)$；压强虽为正，相应体积却没有因升温而变化。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3　题解。** 记 $B=V^2/2-4V$。只需最小化 $e^S-TS$，其导数 $e^S-T$ 随 $S$ 严格递增。若 $0<T\le1$，它在允许的 $S$ 内恒正，下确界由 $S\downarrow0$ 达到极限 $1$、但域内取不到。若 $T\ge e$，导数在域内恒负，下确界是 $S\uparrow1$ 时的 $e-T$，仍取不到。若 $1<T<e$，导数在 $S=\log T$ 由负变正，唯一最小值是 $T-T\log T$。于是下确界为
$$
B+\begin{cases}
1,&0<T\le1,\\
T(1-\log T),&1<T<e,\\
e-T,&T\ge e .
\end{cases}
$$
实际对应内部状态的区域只有 $(T,V)\in(1,e)\times(1,2)$；两个端值的下确界也不能当作一个域内状态。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4　题解。** 在 $S$ 不变时，$dp=-c\,dV$，因此 $\chi_S=1/(Vc)>0$。与定理 4.3 比较得
$$
\frac{\chi_S}{\chi_T}=\frac{1/(Vc)}{a/(VD_U)}
=\frac{D_U}{ac}=\frac{T/a}{Tc/D_U}=\frac{C_V}{C_p}.
$$
因 $D_U=ac-b^2\le ac$，比值不超过 $1$。对于常热容理想气体，固定熵的压强曲线满足 $p/p_0=(V/V_0)^{-\gamma}$，$\gamma=1+\kappa/C$。在该曲线上求导，$(\partial p/\partial V)_S=-\gamma p/V$，所以 $\chi_S=1/(\gamma p)$。等温下 $\chi_T=1/p$，故比值是 $1/\gamma=C/(C+\kappa)$，与两种热容比值一致。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5　题解。** $S$ 部分的一阶导为 $2+4S^3$，在所给区间内正且严格递增，故该部分严格凸。$V$ 部分二阶导为 $1$，也严格凸；任意两个不同的全状态至少有一个坐标不同，所以其和严格凸。Hessian 是对角阵，两个对角元是 $12S^2$ 与 $1$，在 $S=0$ 时并非正定。

当 $|T-2|<1/2$，驻点方程 $2+4S^3=T$ 在域内有唯一解
$$
S_*=\sqrt[3]{(T-2)/4}.
$$
严格凸性保证驻点是唯一最小值。令 $B(V)=(V-2)^2/2-2(V-2)$，将 $2-T=-4S_*^3$ 代入，
$$
F(T,V)=B(V)-3S_*^4
=B(V)-3\left(\frac{|T-2|}{4}\right)^{4/3}.
$$
在 $T=2$，一阶导为 $0$；在邻近的其他 $T$，由显式式子可求出一阶导为 $-S_*$。因此 $F_T(2+h,V)$ 与 $F_T(2,V)$ 的差商是 $-4^{-1/3}|h|^{-2/3}$，趋于 $-\infty$，不存在有限的二阶导数。唯一极小值可以在严格凸但 Hessian 退化时保留，可微逆映射和二阶响应却可能失效。

</div>
