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

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1　题解。** 总能量不变，故由（5.5）有 $T_f=(600+3\cdot300)/4=375\,\mathrm K$。两物体没有作体积功，因此吸热量等于内能改变量，分别为
$$
Q_1=1\cdot(375-600)\,\mathrm J=-225\,\mathrm J,\qquad
Q_2=3\cdot(375-300)\,\mathrm J=225\,\mathrm J.
$$
物体一的温度下降，它的熵变化为 $\log(5/8)\,\mathrm{J/K}<0$；物体二的熵增加 $3\log(5/4)\,\mathrm{J/K}$。总熵变化为 $\log[(5/8)(5/4)^3]\,\mathrm{J/K}=\log(625/512)\,\mathrm{J/K}>0$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2　题解。** 初始总能量为 $aT_0^2+3a(3T_0)^2=28aT_0^2$，等温后是 $4aT_f^2$，取正温解 $T_f=\sqrt7\,T_0$。物体一吸热 $a(T_f^2-T_0^2)=6aT_0^2$。其热容为 $2aT$，物体二的热容为 $6aT$，都随温度变化，所以不能从某一温度直接读出常热容权重。式（5.1）给出
$$
\Delta S=2a(T_f-T_0)+6a(T_f-3T_0)=aT_0(8\sqrt7-20)>0,
$$
其中严格不等式来自 $7>(5/2)^2$。单个物体的熵在本例对温度呈线性，但对内能仍严格凹。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3　题解。** 三者都可交换时，初温平均为 $T_0$，因此共同终温为 $T_0$，总熵增为
$$
C\left[\log 2+\log 1+\log(2/3)\right]=C\log(4/3).
$$
第二个物体被隔开时，第一与第三处于一个能量固定的两物体系统。它们的初温平均仍为 $T_0$，而第二个一直保持 $T_0$。所以整个系统的终温配对和总熵变化都相同。但第二种约束额外固定了第二个物体的内能，可行域更小；它恰好没有排除第一种情形的唯一极大点。例如允许都换热时，可以在保持总能量下将第一物体的小量能量分给第二个；第二种约束不允许这种分配。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4　题解。** 终温为 $(2\cdot280+3\cdot330)/5=310\,\mathrm K$，温差初值为 $50\,\mathrm K$。由（5.8），$\gamma=6(1/2+1/3)\,\mathrm s^{-1}=5\,\mathrm s^{-1}$。以秒计 $t$，两条温度曲线为
$$
T_1(t)=(310-30e^{-5t})\,\mathrm K,\qquad
T_2(t)=(310+20e^{-5t})\,\mathrm K.
$$
温差严格下降，解 $50e^{-5t}=5$ 得 $t=(\log 10)/5$ 秒。把初温代入（5.9），初时总熵增长率等于 $6\cdot50^2/(280\cdot330)=25/154$，单位为 $\mathrm{J/(K\,s)}$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5　题解。** 等热容使平衡温度为 $T_0$，因此
$$
\Delta S=C\log\frac{T_0^2}{(T_0-\varepsilon)(T_0+\varepsilon)}
=-C\log(1-w).
$$
由 $-\log(1-w)=\int_0^w(1-t)^{-1}\,dt$，且在 $[0,w]$ 上 $1\le(1-t)^{-1}\le(1-w)^{-1}$，立刻得到所需上下界。两界之差为 $Cw^2/(1-w)$，故 $\Delta S=C\varepsilon^2/T_0^2+O(\varepsilon^4)$（$T_0,C$ 固定）。式（5.6）中 $\delta$ 是两初温的差 $2\varepsilon$，代入 $(C_1C_2)/(2C_\Sigma T_f^2)=C/(4T_0^2)$ 正好给出同样的二次主项。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1　题解。** 两接触点的体积为 $2,4$。右侧相物质量比例由（6.4）算为 $(5/2-2)/(4-2)=1/4$，左侧为 $3/4$。右侧相所占体积按 $\theta v_+/v$ 计算，为 $(1/4)\cdot4/(5/2)=2/5$；它与物质量比例不相同。在（6.6）的直线段代入 $v=5/2$，得 $f_{\mathrm{eq}}=20$，压力为 $-f_{\mathrm{eq}}'=40$。均匀态比直线高
$$
\left[\left(\frac52-3\right)^2-1\right]^2=9/16,
$$
就是单位物质的量节省的自由能。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2　题解。** 置 $x=v-3$，则 $p_{\mathrm{hom}}(v)=40-4x(x^2-1)$。$p_{\mathrm{hom}}-40$ 关于 $x$ 的一个原函数为 $-x^4+2x^2$。在 $x\in[-1,0]$ 上定积分为 $0-1=-1$，在 $[0,1]$ 上为 $1-0=1$，正负面积相抵。$f''(v)=4(3x^2-1)$，故负曲率范围是 $(3-1/\sqrt3,\,3+1/\sqrt3)$，严格小于平台内部 $(2,4)$。例如在 $1/\sqrt3<x<1$，虽然均匀态的局部曲率已为正，混合的自由能仍严格更低。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3　题解。** $f''(v)=2/v^3>0$ 于 $[1,5]$，因此严格凸。由 Jensen 不等式，给定平均体积时混合的自由能至少是同体积的均匀态值；不同体积若都有正权重，则严格大于。目标函数导数为 $p-1/v^2$，严格递增。若 $0<p\le1/25$，最小点在 $5$；若 $1/25<p<1$，导数在 $1/\sqrt p$ 变号，最小点在那里；若 $p\ge1$，最小点在 $1$。相应最小值为
$$
g(p)=
\begin{cases}
1/5+5p,&0<p\le1/25,\\
2\sqrt p,&1/25<p<1,\\
1+p,&p\ge1.
\end{cases}
$$
两个分界值处也是唯一最小点，并非一整段体积共存，因为体积目标一直严格凸。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4　题解。** 由权重和、体积两个约束相减（将体积约束减去权重和的三倍），得第一和第三个权重相等。令它们各为 $r$，则中间权重是 $1-2r$，$0\le r\le1/2$。第一次总自由能为 $2r+4(1-2r)=4-6r$，在 $r=1/2$ 唯一取最小值 $1$，即只用两端。第二次变为 $2r+1-2r=1$，所有 $r\in[0,1/2]$ 都最优；每个 $0<r<1/2$ 给出三个正权重，例如 $(1/4,1/2,1/4)$。这与定理 6.1 不矛盾：总能找到只用两个点的最优方案，并不等于每个最优方案都至多用两个点。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5　题解。** 令 $x=v-3$。有 $p_{\mathrm{hom}}(v)=30+4x(x^2-1)$，当 $v=2,4$（即 $x=-1,1$）时都为 $30$。$4x(x^2-1)$ 的一个原函数是 $(x^2-1)^2$，两个端点的取值都为零，故
$$
\int_2^4\bigl(p_{\mathrm{hom}}(v)-30\bigr)\,dv=0.
$$
连接两点的直线是 $\ell(v)=50-30(v-3)$，因为平方项在两端为零。然而 $f(3)=49<50=\ell(3)$，单点方案已能将自由能降到直线之下。故该线不是下支撑，也不能是平衡凸包的那一段。等面积条件在这里不够。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 两相体积差为 $1.4-0.8=0.6$，焓差为 $90$，故式 (7.2) 给
$$
p_*'(T)=\frac{90}{300\cdot0.6}=\frac12 .
$$
其单位是压力除以温度。若转化方向颠倒，焓差和体积差同时变号，分子分母都乘 $-1$，因此同一条共存曲线的斜率不会改变。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 式 (7.2) 给 $p_*'=3/2$。将两支的数据代入式 (7.3)：
$$
v_-'=-\frac{-2+3/2}{4}=\frac18,\qquad
v_+'=-\frac{1/2+3/2}{5}=-\frac25.
$$
于是 $\Delta v'=v_+'-v_-'=-21/40<0$，升温时该点附近的共存区宽度缩小；小体积端向右走、大体积端向左走。此处求的是沿共存曲线的导数，不是对每支保持压强不变的体积温度导数。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 两个驻点仍为 $v_0\pm d(T)$，故共存曲线为 $p=p_c+\beta(T-T_c)$。在接触点，平方项关于温度的偏导都为零，熵差 $\Delta s=2\beta d(T)$，焓差 $T\Delta s=2\beta T d(T)$。由 $2d d'=\gamma$ 得 $\Delta v'=2d'=\gamma/d(T)$。$\gamma$ 会改变间距随温度的演化，并经 $d$ 改变熵差和焓差；但压强斜率 $\beta$ 不会因此直接改变，因为 $\Delta s/\Delta v=\beta$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 写两支的一阶方向变化为 $L_\pm=-s_\pm a+v_\pm b$。从正步长看，$g$ 取两支较小者，故导数是 $\min(L_-,L_+)$；从负步长看，除以负步长会反向比较，导数是 $\max(L_-,L_+)$。两值相同恰当 $L_-=L_+$，即 $\Delta v\,b-\Delta s\,a=0$；由 $\Delta v>0$ 与式 (7.2)，等价于 $b=p_*'a$。当方向为同温增压 $(a,b)=(0,1)$，右导数是 $v_-$，左导数是 $v_+$。两者不同，所以在固定温度的压强方向上不可微。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 固定 $T$ 在单支上对 $f_v(T,v_\pm(T,p))+p=0$ 求导，得 $\partial_p v_\pm=-1/f_{vv}(T,v_\pm)$。另一方面 $\partial_p g_\pm=v_\pm$，故 $g_{\pm,pp}=-1/f_{vv}$。等温压缩系数是 $-v_\pm^{-1}\partial_p v_\pm$，于是为 $1/(v_\pm f_{vv})$。两处曲率正、体积正，所以这些都是有限值。但整体 $g$ 在共存点是两支的下包络，压强方向左右一阶导数为两个不同的体积；既然一阶导数都不相同，就不能在该点谈有限的普通二阶导数。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** $d=\sqrt{2(1/4)/8}=1/4$，故共存偏移为 $x=\pm1/4$。曲率为零要求 $x=\pm d/\sqrt3=\pm1/(4\sqrt3)$。由式 (8.3) 且 $a\tau=-b d^2$，
$$
h=-b x^3+bd^2x=\tfrac23 bd^2x
$$
在这两处成立，故 $|h|=2bd^3/(3\sqrt3)=1/(12\sqrt3)$。这两处是一个局部驻点失去正曲率的参数；全局两井等低的对称压力是 $h=0$。若 $h$ 非零，同样大小的正、负偏移中必有一侧自由能严格更低，不能把局部曲率刚好为零当成共存判据。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 对 $\tau<0$ 有
$$
\Delta v=2\sqrt{a/b}\,(-\tau)^{1/2},\qquad
\Delta s=2\delta\tau\,\Delta v=-4\delta\sqrt{a/b}\,(-\tau)^{3/2}.
$$
焓差就是这一个熵差乘 $T=T_c+\tau$。由于 $T_c>0$、$\delta\ne0$，绝对值的首项为 $4|\delta|T_c\sqrt{a/b}\,(-\tau)^{3/2}$。虽然体积差仍按平方根消失，此处共存曲线的温度导数也趋于零，焓差才多出一次幂。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 记 $A=a\tau>0$。当 $h=0$，解 $x=0$ 处对 $x$ 的偏导为 $A$，非零，所以小 $h$ 的内部解光滑。又因 $Ax+bx^3$ 是奇函数，该逆解关于 $h$ 也是奇函数。令 $x=c_1h+c_3h^3+O(h^5)$，代入 $Ax+bx^3+h=0$，一次项给 $c_1=-1/A$，三次项给 $A c_3+b c_1^3=0$，故
$$
x=-\frac h{a\tau}+\frac{b h^3}{(a\tau)^4}+O(h^5)
\quad(\tau>0\text{ 固定}).
$$
随着 $\tau\downarrow0$，两个系数均变大，三次项相对一次项的大小是 $b h^2/(a\tau)^3$；若保持的 $h$ 没有比 $(a\tau)^{3/2}/\sqrt b$ 更小，就不能将三次项当作一致的小修正。在 $\tau=0$ 应改用立方根响应。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 在 $T=T_c$ 且 $h$ 足够小时，唯一内部最小点满足 $h=-b x^3$。减去原共存值及 $v_0h$ 后，自由能只剩 $b x^4/4+h x=-3b x^4/4$，故
$$
g(p)-g(p_0(T_c))-v_0h=-\frac34 b^{-1/3}|h|^{4/3}.
$$
除以 $h$ 再令 $h\to0$，剩余项趋零，因此 $g$ 的一阶导数存在、等于 $v_0$。对 $h\ne0$，一阶导数为 $v_0-b^{-1/3}\operatorname{sgn}(h)|h|^{1/3}$。其与临界处导数的差再除以 $h$，得 $-b^{-1/3}|h|^{-2/3}$，无有限极限，故临界点没有有限的二阶导数。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 混合两端体积 $v_0-d,v_0+d$，由杠杆式得到大体积相的物质量比例为 $(1+y)/2$。同体积的均匀态减去混合自由能，恰为公切线与均匀曲线之差
$$
\frac b4(x^2-d^2)^2=\frac b4d^4(1-y^2)^2
=\frac{a^2}{4b}|\tau|^2(1-y^2)^2.
$$
对固定 $|y|<1$，最后因子严格正，故能量差按 $|\tau|^2$ 消失；若 $y=\pm1$，它从一开始就是零，因为不需要混合。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**9.1** 固定 $N_2$ 求偏导给 $\partial x/\partial N_1=(1-x)/N$，固定 $N_1$ 则给 $\partial x/\partial N_2=-x/N$。因此 $\mu_1=g+(1-x)g',\ \mu_2=g-xg'$。只在固定 $T,p$ 下改变组成时，$d\mu_1=(1-x)g''dx,\ d\mu_2=-xg''dx$。乘以 $x$、$1-x$ 后相加，得到零。零和不是说每一项都为零，而是两个偏导来自同一个广延自由能。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**9.2** 每种气体的始态为同温同压的纯气，终态分压为 $p/2$。各自的化学势变化是 $RT\log(1/2)=-RT\log2$。两种各一摩尔，故 $\Delta G_{\rm mix}=-2RT\log2$，在固定 $p,N_1,N_2$ 下取负温度导数得 $\Delta S_{\rm mix}=2R\log2$。由 $\Delta H_{\rm mix}=\Delta G_{\rm mix}+T\Delta S_{\rm mix}$ 得零。这里混合自由能的下降由熵项贡献。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**9.3** 写 $p_B=p$。组分 $1$ 在 $A$ 的分压是 $p/2$，在 $B$ 的分压是 $3p/4$。在同温纯气的参考下，由（9.3）或对 $RT/p$ 积分，$\mu_{1,B}-\mu_{1,A}=RT\log(3/2)>0$。若从 $B$ 转 $\tau>0$ 摩尔到 $A$，合计 $G$ 的一阶变化是 $-\tau RT\log(3/2)<0$。移动方向是 $B$ 到 $A$，虽然 $B$ 的总压更低；膜上该组分的驱动力看分压而非总压。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**9.4** 令 $h(x)=-x\log x-(1-x)\log(1-x)$。纯物质同温同压的参考自由能已在 $\Delta G_{\rm mix}$ 内减去，目标只剩 $RT h(x)$。$h'(x)=\log[(1-x)/x]$ 为零当且仅当 $x=1/2$；$h''(x)=-1/[x(1-x)]<0$，且端点 $h(0)=h(1)=0$。所以最大值为 $RT\log2$，只在等摩尔组成取得。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**9.5** 由于 $x(1-x)\le1/4$，（9.5）有 $g''(x)\ge4RT$。把 $g(x)-2RT x^2$ 记作 $k(x)$，则 $k$ 凸。用 $k$ 的中点不等式并移回二次项，得
$$
\frac{g(\bar x-a)+g(\bar x+a)}2-g(\bar x)\ge 2RT a^2 .
$$
对 $g$ 在 $\bar x$ 两侧展开，奇的一阶项相消，故差值也等于 $\tfrac12 g''(\bar x)a^2+o(a^2)=RT\,a^2/[2\bar x(1-\bar x)]+o(a^2)$。在 $\bar x=1/2$ 处，下界的系数恰是首项的系数。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**10.1** 纯组分线性项对两化学势的贡献分别为 $g_1^*,g_2^*$，理想项分别为 $RT\log x,RT\log(1-x)$。例如 $\mu_1$ 中的理想项除以 $RT$ 后是 $x\log x+(1-x)\log(1-x)+(1-x)\log[x/(1-x)]=\log x$。非理想项对 $\mu_1$ 的贡献是 $\Omega[x(1-x)+(1-x)(1-2x)]=\Omega(1-x)^2$，对 $\mu_2$ 的贡献是 $\Omega[x(1-x)-x(1-2x)]=\Omega x^2$。因此
$$
\mu_1=g_1^*+RT\log x+\Omega(1-x)^2,\qquad
\mu_2=g_2^*+RT\log(1-x)+\Omega x^2.
$$
固定 $T>0$ 与内部 $x$，$\Omega\to 0$ 时只剩纯物质项与理想混合项。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**10.2** 比较的两态组成平均相同，因此纯组分项抵消。均匀态 $f_\eta(1/2)=-\log2+\frac12\log3$。分相态两相比例都为 $1/2$，各相 $f_\eta$ 相同，且 $f_\eta(1/4)=-\log4+\frac98\log3$。故所求为 $RT[\log2-\tfrac58\log3]=\tfrac{RT}{8}\log(256/243)>0$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**10.3** 在 $x=1/4$，有 $f_\eta''(1/4)=16/3-5=1/3>0$，故对保持平均组成、各组成足够近的扰动，局部凸性阻止自由能降低。同时 $f_\eta'(1/4)=-\log3+5/4>0$，因为 $e^{5/4}\ge 1+5/4+(5/4)^2/2>3$。这个点位于 $(0,1/2)$，而 $f_\eta'$ 在左半区由负变正的唯一内点就是 $x_{\rm b}^-$，故 $x_{\rm b}^-<1/4<1/2<x_{\rm b}^+$。由定理 10.1，取公切两相的适当权重便可使自由能严格下降。两项结论比较的是不同大小的组成变化。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**10.4** 边界 $\eta=2$ 等价于 $T_c=\Omega/(2R)$。在 $T=T_c$，
$$
g''(x)=RT_c\left(\frac1{x(1-x)}-4\right)\ge0,
$$
且只在 $x=1/2$ 等于零。任意内点区间上对此二阶导数积分为严格正，所以 $g'$ 严格递增；闭区间上的严格凸性由连续性延拓。凸性证明任何保总组成的分相都不能使 $G$ 降低，不同的实际相组成还会给严格增加。单点零曲率没有制造一条平直的共存段。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**10.5** 对 $m=m_{\rm b}\in(0,1/2)$，（10.3）的右端点满足 $\log[(1+2m)/(1-2m)]=2(2+\delta)m$。使用对 $0<2m<1$ 收敛且各项为正的级数，
$$
2\delta m=\frac{16}{3}m^3+\frac{64}{5}m^5+\cdots.
$$
第一项已给 $m^2\le3\delta/8$，所以 $m\to0$。除以 $2m>0$ 后可在固定的近零邻域截断为 $\delta=\frac83m^2+O(m^4)$，推出 $m_{\rm b}^2\sim3\delta/8$。另由（10.2）精确有 $m_{\rm s}^2=\tfrac14(1-2/(2+\delta))=\delta/[4(2+\delta)]$，故 $m_{\rm s}^2\sim\delta/8$。两者取正平方根，得到所求。

</div>


## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 进度 $\xi$ 时，$N_A=a-\xi$、$N_B=b+\xi$，反应商 $Q=p_B/p_A=(b+\xi)/(a-\xi)$。令 $Q=K(T)>0$，得到 $\xi_{\rm eq}=(Ka-b)/(1+K)\in(-b,a)$。两者平衡量为 $(a+b)/(1+K)$、$K(a+b)/(1+K)$，故摩尔分数为 $1/(1+K)$、$K/(1+K)$。$\Delta\nu=0$ 使两个分压的共同总压因子相除，进度和组成均不含 $p$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 初始两单位 $A$，消耗一半即 $2\xi_{\rm eq}=1$。由 $(1-\xi_{\rm eq})^{-2}=1+4Kp/p^\circ$，得 $p=3p^\circ/(4K)$。任意正压下从显式式子求导，
$$
\frac{d\xi_{\rm eq}}{d\log(p/p^\circ)}
 =\frac{2Kp}{p^\circ}(1+4Kp/p^\circ)^{-3/2}>0 .
$$
这里 $\Delta\nu=-1$ 且 $G''>0$，正是命题 11.2 预测的符号。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** $\nu_{\rm in}=0$，加惰性量时固定进度，参与反应的各 $N_i$ 不变，总量 $N$ 增加。故 $\partial_{N_{\rm in}}\log Q=-\Delta\nu/N$。对 $G'(\xi_{\rm eq})=0$ 隐式求导得
$$
\frac{d\xi_{\rm eq}}{dN_{\rm in}}
 =\frac{RT\,\Delta\nu}{N(\xi_{\rm eq})G''(\xi_{\rm eq})}.
$$
恒温定容时，参与反应的分压为 $N_iRT/V$，在固定进度下不受惰性组分影响；因此反应商及由它等于同一 $K(T)$ 所确定的平衡进度也不变。两种操作分别固定总压与体积，不能混用其结论。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 积分 $d\log K/dT=\vartheta/T^2$ 得 $K(T_2)=K_1\exp[\vartheta(1/T_1-1/T_2)]$。若 $T_2>T_1$，指数为正，故 $K$ 严格增大。乘积 $\vartheta(1/T_1-1/T_2)$ 无量纲。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** Helmholtz 自由能 $F=G-pV$ 满足 $dF=-S\,dT-p\,dV+\sum_i\mu_i\,dN_i$。在给定组成上 $pV=NRT$，故定压与定容的分压 $pN_i/N$ 和 $N_iRT/V$ 相同；两种一阶导数都是 $\sum_i\nu_i\mu_i$。沿定容路径继续改变进度，$\partial_\xi\log p_i=\nu_i/N_i$，所以 $F''=RT\sum_i\nu_i^2/N_i$。而定压路径还有 $-\Delta\nu/N$ 的稀释项，故 $G''=F''-RT(\Delta\nu)^2/N$。一阶比较同一状态的化学势，二阶比较沿各自约束路径的变化率，两路径不必相同。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 令 $b=c_B$，则 $c_A=M-b$。从 $\dot b=k_+(M-b)-k_-b$ 得正平衡 $b_*=Mk_+/(k_++k_-)$，并有
$$
b(t)=b_*+(b(0)-b_*)e^{-(k_++k_-)t}.
$$
参考态满足 $k_+c_A^*=k_-c_B^*$，故 $\partial_{c_B}\mathscr H-\partial_{c_A}\mathscr H=\log[k_-b/(k_+(M-b))]$。沿轨迹的导数是 $(u-v)\log(v/u)\le0$，其中 $u=k_+(M-b),v=k_-b$，等号仅在正平衡。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 变化向量为 $(-2,1)$，故 $(1,2)$ 是一个正守恒向量。设 $M=c_A+2c_B>0$、$K=k_+/k_-$，由详细平衡得 $c_B=Kc_A^2$。二次方程的正根
$$
c_A=\frac{\sqrt{1+8KM}-1}{4K},\qquad c_B=Kc_A^2
$$
给唯一可行的正平衡，另一根为负。这里 $Kc_A^2$ 的单位仍为浓度，且 $KM$ 无量纲。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 逐边详细平衡等价于 $c_B/c_A=K_{AB}$、$c_C/c_B=K_{BC}$、$c_A/c_C=K_{CA}$。相乘给必要条件；反之，任选正的 $c_A$，按前两式定出另两项，乘积条件恰使第三式成立。在给定例中三个比的乘积为 $8\ne1$，但若浓度全等于 $c>0$，则每条边沿环净流为 $c$，每个节点的净流入与净流出等大，因而浓度恒定。这是平衡而非详细平衡，不能用作（12.2）的逐边参考态。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 取变化向量 $(-1,1,0)$、$(0,-1,1)$，于是
$$
\sum_r s_rs_r^{\mathsf T}=\begin{pmatrix}1&-1&0\\-1&2&-1\\0&-1&1\end{pmatrix}.
$$
在 $S=\{x:x_1+x_2+x_3=0\}$ 上，$(1,0,-1)$、$(1,-2,1)$ 分别是特征值 $1,3$ 的特征向量，故 $\lambda_S=1$。所有正、逆一阶速率均不小于 $k_{\min}\delta$，各浓度至多为 $M$。所以 $L_{\min}=k_{\min}\delta$ 合法，式（12.4）可用 $\kappa=2k_{\min}\delta/M$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 设 $b=c_B$，$c_A=M-b$，则
$$
\dot b=k_+(M-b)b-k_-b^2=b[k_+M-(k_++k_-)b].
$$
$b=0$ 与 $b_*=k_+M/(k_++k_-)\in(0,M)$ 都是平衡。若 $0<b(0)<b_*$，导数为正，解不能穿过平衡点（由唯一性），于是单调上升并有极限；若极限严格小于 $b_*$，导数最终有严格正下界，矛盾。若 $b_*<b(0)<M$，同理单调下降到 $b_*$；初值等于 $b_*$ 则恒定。初值 $b(0)=0$ 则一直在边界，说明非负相容类中的全部初值未必都趋于同一个平衡。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $1/C_1+1/C_2=-1/8+1/3=5/24$，所以二阶导数是 $-(5/24)/200^2=-1/192000$。它严格为负，故在总能量固定时这是严格局部熵极大，不只是等温驻点。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 倒热容和是 $-1/4+1/5=-1/20$。由 (13.2)，$\mathcal S(e)-\mathcal S(0)=e^2/(40T^2)+o(e^2)$，任一足够小的非零交换都会提高总熵。温度 $T$ 仍正；负的是系统一的 $dE/dT$，不会把它的 $1/T$ 变成负数。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 零点的两熵一阶导数都是 $2$，公共温度为 $1/2$；两二阶导数是 $1,-1$，故热容为 $-4,4$。沿 $z=-e$，常数取零时总熵精确等于 $ae^4$。所以 $a=-1$ 给严格局部极大，$a=0$ 给平坦的非严格极值，$a=1$ 给严格局部极小。这三种状态的二阶数据完全相同。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 原来的总正热容是 $11<12$，所以等温局部稳定。新增后为 $13>12$，取方向 $(v_0,v_1,v_2,v_3,v_4)=(-13,2,3,6,2)$，总能量变化之和为零，并有 $T^2Q(v)=13^2/12-13=13/12>0$。因此添加了一个正热容热浴仍可能使原等温失稳。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 沿交换方向，$T_1'(0)=1/C_1$，$T_2'(0)=-1/C_2$，故 $\dot e=-\kappa(1/C_1+1/C_2)e+o(e)$。倒热容和为正时线性化衰减，同时总熵 Hessian 为负；为负时线性化增长，同时总熵 Hessian 为正。临界等号时，线性化与二阶熵条件都不能决定；这里的速率来自题给热流模型，不是仅靠熵极大原则算出的。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 目标对能量的导数是 $1/(E+2)-\beta$，严格递减。若 $0<\beta\le1/3$，它在右端仍非负，故唯一最大点是 $1$；若 $\beta\ge1$，在左端已经非正，最大点为 $-1$。在 $1/3<\beta<1$ 时，唯一内点为 $1/\beta-2$，扫过整个 $(-1,1)$，所以没有跳过的内点。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** $E=1/2$ 在中心区间，$S_{\rm env}(1/2)=\beta_c/2$。原熵为 $\beta_c/2-\gamma(1/4-1)^2$，所以缺口 $9\gamma/16$。用权重 $3/4$ 给 $E=1$、$1/4$ 给 $E=-1$，平均能量为 $1/2$，它们的熵的同权平均是 $\beta_c/2$，恰为弦的读数。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 令 $\epsilon=1$ 当 $\delta<0$，$\epsilon=-1$ 当 $\delta>0$。在 $E=\epsilon$ 邻域展开驻点式 $4\gamma E(E^2-1)=-\delta$，左边首项为 $8\gamma(E-\epsilon)$，导数不为零。故 $E=\epsilon-\delta/(8\gamma)+O(\delta^2)$。代入 $\Phi=-\delta E-\gamma(E^2-1)^2$，得到 $\Phi=-\epsilon\delta+O(\delta^2)$；左导数是 $-1$，右导数是 $1$。这与凸函数斜率向上跳的方向一致。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 激发态概率为 $p=(1+e^{\Delta/T})^{-1}$，故 $\bar E=\Delta p$、方差为 $\Delta^2p(1-p)$。直接微分得 $dp/dT=(\Delta/T^2)p(1-p)$，所以 $d\bar E/dT=\Delta^2p(1-p)/T^2$，正好等于方差除以 $T^2$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 目标就是 $(\beta_0-\beta)E$。$\beta<\beta_0$ 时最大点唯一为 $1$，$\beta>\beta_0$ 时唯一为 $-1$；在 $\beta=\beta_0$，所有能量都给同一最大值。于是虽有侧极限跳变，任意内点仍能在该斜率被选出。四次模型不可选内点的原因是熵在弦下方，本题是熵本身等于整条弦。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**习题 15.1 解。** 对总热容 $3C_0$，热体的权重为 $2/3$。加权几何均值给 $T_*=(8\Theta)^{2/3}\Theta^{1/3}=4\Theta$，而直接接触的能量平衡给 $T_{\mathrm{eq}}=(2\cdot8+1)\Theta/3=17\Theta/3$。因此 $W_{\max}=3C_0(17\Theta/3-4\Theta)=5C_0\Theta$。可逆终态更凉，是因为这笔能量以功传到了两块物体之外。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**习题 15.2 解。** 定总熵给
$$
 C_h\log(T_h/T_{h0})+C_c\log(T_c/T_{c0})=0,\qquad
 T_c(T_h)=T_{c0}(T_{h0}/T_h)^{C_h/C_c}.
$$
瞬时吸热是 $-C_h\,dT_h$，而可逆效率为 $1-T_c(T_h)/T_h$。故
$$
 W=C_h\int_{T_*}^{T_{h0}}\left(1-\frac{T_c(x)}{x}\right)dx
 =C_h(T_{h0}-T_*)-C_c(T_*-T_{c0}),
$$
其中用了 $T_c'(x)=-(C_h/C_c)T_c(x)/x$。这正是初末总内能差。随着热体降温、冷体升温，$T_c/T_h$ 增加直至一，效率降到零；用初始效率乘整段正吸热，会多算输出功。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**习题 15.3 解。** 由 $S_i'(T)=\kappa_i$、$U_i'(T)=\kappa_i T$，可分别取 $S_i(T)=\kappa_i T$、$U_i(T)=\kappa_i T^2/2$，常数项不影响比较。因而
$$
 T_*=\frac{\kappa_h T_{h0}+\kappa_c T_{c0}}{\kappa_h+\kappa_c},\qquad
 W_{\max}=\frac{\kappa_h\kappa_c}{2(\kappa_h+\kappa_c)}
                (T_{h0}-T_{c0})^2 .
$$
末式由带权平方和减去总权乘均值的平方得到。这次熵是温度的线性函数，并非对数；几何平均并不是所有热容模型共用的等熵终温。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**习题 15.4 解。** 等温可逆点为 $\sqrt{T^2-d^2}$，直接接触停在 $T$。因此
$$
 W_{\max}=2C_0(T-\sqrt{T^2-d^2})
          =\frac{2C_0d^2}{T+\sqrt{T^2-d^2}}
          =\frac{C_0}{T}d^2+O(d^4)
$$
（固定 $T$）。直接接触的总熵增是
$$
 S_{\mathrm{gen}}=C_0\log\frac{T}{T+d}+C_0\log\frac{T}{T-d}
 =C_0\log\frac{T^2}{T^2-d^2}>0.
$$
这里第一块降温时熵减，第二块升温时熵增，合起来才是不可逆损失的读数。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**习题 15.5 解。** 令 $C=C_h+C_c$；总熵比初态高 $s$ 的同温终点是 $T_s=T_*e^{s/C}$，因为两个同温终态间的总熵差是 $C\log(T_s/T_*)$。在 $T_s$ 处用每块的能量对熵的切线，因其他终态熵和与此相同，得到最小总能量 $U_h(T_s)+U_c(T_s)$；均温终态在这些允许状态上取得下界。因此
$$
 W\le W_{\max}-C T_*(e^{s/C}-1).
$$
若只用 $T_*$ 处的切线，则为 $W\le W_{\max}-T_*s$。由于 $s>0$ 时 $e^{s/C}-1>s/C$，前一结果严格更紧。能量下界说明在固定终态熵内无法再改进；并不保证任意给定装置能实现这个终态。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** 将 $x=2$ 与 $x=1/2$ 分别代入 (16.2) 的常热容形式，最大功为
$$
 W_{\max,h}=CT_0(1-\log 2),\qquad
 W_{\max,c}=CT_0(\log 2-1/2).
$$
两笔都正。若直接接触，则 $W=0$；末态可用功也为零，由 (16.1) 得两种总熵产分别为 $C(1-\log 2)$、$C(\log 2-1/2)$。也可由物体熵变 $C\log(T_0/T)$ 与热库熵变 $C(T-T_0)/T_0$ 相加复核。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 直接阶段没有输出功，把物体熵变与热库熵变相加得到
$$
 S_{\mathrm{gen}}=[S(T_1)-S(T_i)]-[U(T_1)-U(T_i)]/T_0
 =[\mathcal B(T_i)-\mathcal B(T_1)]/T_0.
$$
这里 $S_{\mathrm{gen}}$ 是物体、热库和辅助装置的总熵账，并非只指物体自身熵变。第二阶段可逆，不增加总熵，交出 $\mathcal B(T_1)$ 的功。所以总功就是 $\mathcal B(T_1)$，比全程可逆的 $\mathcal B(T_i)$ 小 $T_0 S_{\mathrm{gen}}$；因为 $T_i>T_1>T_0$，损失严格为正。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** 分别记两块相对于 $T_0$ 的可用功为 $\mathcal B_i$。接环境时可分别可逆地到 $T_0$，最大总功是 $\mathcal B_h(T_{h0})+\mathcal B_c(T_{c0})$。而只靠两块相互交换时，可逆路径初末总熵一样，故
$$
 W_{\max}^{\mathrm{pair}}
 =\mathcal B_h(T_{h0})+\mathcal B_c(T_{c0})
    -\mathcal B_h(T_*)-\mathcal B_c(T_*).
$$
因此有环境时的最大功不小于无环境时，在 $T_0=T_*$ 才相等；其余情形两块相互换功后仍共同高于或低于环境，仍可再接环境利用剩下的温差。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 把 (16.2) 的积分方向调整到从较低温到较高温，并同时将有符号的 $s-T_0$ 写成 $|s-T_0|$，得到沿两温点之间 $\mathcal B(T)=\int_{\min(T,T_0)}^{\max(T,T_0)}C(s)|s-T_0|\,ds/s$。用 $C_-/ (T_0+\delta)\le C(s)/s\le C_+/(T_0-\delta)$，以及 $\int |s-T_0|\,ds=(T-T_0)^2/2$，即得
$$
 \frac{C_-}{2(T_0+\delta)}(T-T_0)^2\le \mathcal B(T)
 \le \frac{C_+}{2(T_0-\delta)}(T-T_0)^2 .
$$
两个方向的温差都服从同样的二次界。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 沿可逆路径气体的压强为 $p=nRT_0/V$，因此 $W_{\mathrm{tot}}=nRT_0\log(V_f/V_i)$；排开环境的参考功是 $p_0(V_f-V_i)$，在压缩时允许为负。用 $nRT_0=p_0V_f$、$x=V_i/V_f>0$，相减得
$$
 W_{\mathrm{use}}=p_0V_f(x-1-\log x)\ge0.
$$
等号仅在 $x=1$。对膨胀和压缩都一样：压缩时总功为负，但环境压强为压缩实际提供的那份参考功更大，留下的有用份额仍非负。这与 (16.3) 在 $\Delta U=0,\ S_{\mathrm{gen}}=0$ 且 $\Delta S=nR\log(V_f/V_i)$ 时完全一致。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

由 $\theta_i=4\bar x_i-1$，三个份额依次为 $1/2,1/4,1/4$，它们的重心正是题给组成。三相各自接触 $\ell=0$，所以总能量为零且达到全局下界。要用两相也得零，两个正份额点都必须各是其二次井的零点；但任意两个 $v_i$ 的线段不能包含这个重心，因为它在三角形内部而不在任一边上，故不能只用两相取得。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

令 $\delta=(-1,-1,-1,3)$。这四个量相加为零，按题给组成加权后也为零，故将权变为 $(1/4,1/4,1/4,1/4)+t\delta$ 保持原平均组成。前三项能量为 $1$、最后为 $0$ 时，能量变化为 $-3t$，应取 $t>0$；取 $t=1/4$ 可将前几相去掉而仍保持同一组成。若最后一项也是 $1$，任意许可的 $t$ 都不改总能量，因为变化仅是份额重新配给。此时同样可取 $t=1/4$ 删除冗余的正份额。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

沿切向 $e_i-x$，
$$
 Dg(x)[e_i-x]=2c\,x\cdot(e_i-x)=2c(x_i-|x|^2).
$$
所以 (17.2) 给 $\mu_i=g_0+2cx_i-c|x|^2$。对组分乘相应摩尔份额再求和，$\sum_i x_i\mu_i=g_0+2c|x|^2-c|x|^2=g(x)$，与广延性一致。沿单形切向求导已经包含了约束 $\sum_i x_i=1$，不能只取自由空间中的第 $i$ 个分量导数充作 $\mu_i$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

在 $x\in[0,1]$ 取 $g_1(x)=(x-1/4)^2,\ g_2(x)=(x-3/4)^2$，共同水平切线是 $\ell=0$，分别在 $1/4,3/4$ 接触且始终位于两曲线之下。总组成取 $1/2$，两接触相等权混配的能量为零。若还可选择第三相 $g_3(x)=-1$，单独取第三相、组成 $1/2$，就能达到 $-1$。旧切线不再是所有候选相的全局下界，所以公切只对两个已画出的相成立，不是全局共存的证明。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

总组成等于零，任何正份额所对应的 $x$ 都必须是零，所以 $G(0)=g(0)=0$。若有限斜率直线从下方接触，它必须形如 $\ell(x)=a x$，在每个正 $x$ 上有 $a x\le-\sqrt x$，即 $a\le-1/\sqrt x$。当 $x\downarrow0$，后者无下界，矛盾。$x=0$ 是单形边界而非相对内点，正是命题反方向排除的情形；这里的支撑可以是竖直的，不一定能写成有限斜率的能量下界。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

有 $\sum_i u_i^2=2$，$\sum_i u_i^2/x_i=4/(1-\epsilon)$。故 (18.2) 的二阶型是
$$
 \kappa\left(\frac4{1-\epsilon}-5\right),
$$
在 $0<\epsilon<1/5$ 时严格为负，在 $\epsilon=1/5$ 时为零，其余较大 $\epsilon$ 下为正。等比例中心对所有切向都有 $(3-5/2)\kappa |u|^2=\kappa|u|^2/2$，此方向的值为 $\kappa>0$。所以远靠二元边的局部曲率下降，并不表示等比例的中心也在同一方向失稳。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

关于 $t=0$ 展开，熵部分为
$$
 (1/2+t)\log(1/2+t)+(1/2-t)\log(1/2-t)
 =-\log2+2t^2+\frac43t^4+O(t^6).
$$
奇次项和由交换两个组分完全消去，四次系数也可直接从 $(x\log x)^{(4)}=2/x^3$ 得到。相互作用项是 $\chi(1/4-t^2)$，在 $\chi=2\kappa$ 时恰抵消二次项。因此能量相对中心的首项为 $4\kappa t^4/3>0$，中心仍是严格局部极小，只是不能用正二阶下界刻画。二元允许的方向只有 $(a,-a)$，从未出现三阶和不为零的情形。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

中心的切向 Hessian 为 $(3-29/10)\kappa|u|^2=\kappa|u|^2/10$，严格为正。三份富集配方等权混合保持中心总组成，能量相对均相低
$$
 g(v)-g(x^\circ)=\kappa\left(\frac{\log2}{3}-\frac{29}{120}\right)<0.
$$
例如由 $e^{7/10}>1+7/10+(7/10)^2/2+(7/10)^3/6>2$ 得 $\log2<7/10<29/40$。所以它确实是一份全局上更好的竞争方案；并不要求先知道真正共存相的组成。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

令 $\theta_i$ 为富含第 $i$ 个组分的相的份额。每个坐标的混配值为 $\bar x_i=1/6+\theta_i/2$，于是
$$
 (\theta_1,\theta_2,\theta_3)
 =(2\cdot 5/12-1/3,\ 2/3-1/3,\ 1/2-1/3)
 =(1/2,1/3,1/6).
$$
全部非负且和为一，证明这个配方可行。它只是给最小能量一个上界；若另有不同组成的若干相能更低，就不最优。第十七章的全局支撑平面才可把可行方案变成证书。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

线性函数的二阶导数为零，故不改变切向 Hessian；其加减也不改变函数是否凸。在任意指定重心的混配中，
$$
 \sum_j\theta_j\sum_i c_i x_i^{(j)}=\sum_i c_i\bar x_i,
$$
是与方案无关的常量，所以不改两方案的能量差。若把单相函数本身看作可自由改变全局组成的函数，中心却不一定仍是局部极小：当 $c_i\ne c_j$ 时，沿 $e_i-e_j$ 的新一阶导数是 $c_i-c_j\ne0$，可选反号方向降低能量。对此点要区分单相函数的未约束局部驻点与固定总组成的分相比较，后者中的所有线性项仍精确抵消。

</div>

## 第十九章

[返回第十九章](19_relaxed_heat_capacity_and_constrained_schur_complement.md#习题)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 对内部坐标求导，有 $F_z=b\theta+kz$，所以 $z_*=-b\theta/k$。冻结时取 $z=0$，由 $-T_0F_{TT}$ 得 $C_{\mathrm{fr}}=c$。将平衡 $z_*$ 代回，多出的项为 $-b^2\theta^2/(2k)$，所以 $C_{\mathrm{rel}}=c+T_0b^2/k$。直接消元的增量与 (19.1) 一致，且 $z_*'(T_0)=-b/k$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 无约束时，容量增量除以 $T_0$ 为 $b_1^2/k_1+b_2^2/k_2$；固定总量时为 $(b_1-b_2)^2/(k_1+k_2)$。前者减去后者，通分得
$$
\frac{(k_2 b_1+k_1 b_2)^2}{k_1 k_2(k_1+k_2)}\ge0 .
$$
取等当且仅当 $b_1/k_1+b_2/k_2=0$，也就是无约束响应的两个坐标增量之和本来就是零。这时总量约束没有排掉最优方向。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** $K_0=I$ 时 (19.2) 右边是 $b_0$ 在允许子空间上正交投影的平方长度。三个投影依次为 $(0,0,0)$、$(1,0,0)$、$(1,2,0)$，所以容量增量依次为 $0,T_0,5T_0$。第一种允许内部改变第三坐标，但这一方向不和温度耦合，所以并没有增量。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 以 $y$ 为变量时，链式法则给 $K'=R^{\mathsf T}KR$、$b'=R^{\mathsf T}b$。因 $R$ 可逆，$(K')^{-1}=R^{-1}K^{-1}R^{-\mathsf T}$，故
$$
(b')^{\mathsf T}(K')^{-1}b'
=b^{\mathsf T}R R^{-1}K^{-1}R^{-\mathsf T}R^{\mathsf T}b
=b^{\mathsf T}K^{-1}b.
$$
温度变化时固定 $y$ 等价于固定 $x$，所以冻结项也不变；同一物理操作没有因选坐标不同而改变。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 支路斜率为 $(-b_1/\delta,-b_2)^{\mathsf T}$，增量为 $T_0(b_1^2/\delta+b_2^2)$。若 $b_1=0$，变软方向没有被温度推到，斜率和增量均保持有限；若 $b_1\ne0$，第一分量斜率的模与增量都发散。当 $\delta=0$，$K$ 不再可逆，隐函数定理失去前提。此时由更高阶能量项决定分支或响应，不能在逆矩阵公式里直接除以零。

</div>

## 第二十章

[返回第二十章](20_complex_heat_capacity_and_relaxation_spectrum.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 变换后 $A=mk=\lambda$，$d=\sqrt m\,b$，所以
$$
C(\omega)=C_{\mathrm{fr}}+\frac{T_0b^2/k}{1+\mathrm i\omega/(mk)}.
$$
零频与高频的差为 $\Delta C=T_0b^2/k$，就是单坐标的静态 Schur 增量。损耗为 $\Delta C\,t/(1+t^2)$，其中 $t=\omega/(mk)$；其导数的符号随 $1-t^2$ 变化，因此峰在 $\omega=mk$，高度 $\Delta C/2$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 将两项分别按 (20.4) 代入，结果为
$$
C_{\mathrm{loss}}(1)=\left(\tfrac12+\tfrac4{17}\right)\Delta=\tfrac{25}{34}\Delta,\quad
C_{\mathrm{loss}}(2)=\left(\tfrac25+\tfrac25\right)\Delta=\tfrac45\Delta,\quad
C_{\mathrm{loss}}(4)=\tfrac{25}{34}\Delta .
$$
两个单项各在自己的衰减率处达到峰值，但另一项同时也随频率变化；两处各自的峰位上，总和都比中间的某一点小。要确定总峰，要对整个和作比较，而不是只看两个单项峰的位置。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** $A$ 是对角矩阵，$d=M^{1/2}b$ 的第二分量为零，故 (20.2) 中第二坐标不贡献任何项，改变它的衰减率不会改变 $C(\omega)$。但独立于温度驱动的第二坐标仍满足 $\dot x_2=-M_{22}K_{22}x_2$，非零初始扰动会指数衰减。看不到它不等于它没有动力学。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 写 $\theta=\operatorname{Re}(\Theta e^{\mathrm i\omega t})$，解 $\dot y=-mk\,y-\sqrt m\,b\theta$ 得 $\widehat y=-\sqrt m\,b\Theta/(mk+\mathrm i\omega)$。对时间求导，并作一次周期平均，得到
$$
\overline{\dot y^2}=\frac{\omega^2 m b^2\Theta^2}{2[(mk)^2+\omega^2]}.
$$
由 (20.2) 同一模型的损耗为 $C_{\mathrm{loss}}(\omega)=T_0 m b^2\omega/[(mk)^2+\omega^2]$，乘 $\omega\Theta^2/(2T_0)$ 正好与刚算出的平均耗散相同。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 逐项除以 $\omega$ 后积分，有
$$
\int_{\omega_1}^{\omega_2}C_{\mathrm{loss}}(\omega)\,\frac{d\omega}{\omega}
=\sum_\lambda\Delta C_\lambda
\left[\arctan(\omega_2/\lambda)-\arctan(\omega_1/\lambda)\right].
$$
括号在给定有限频带中严格小于 $\pi/2$；若温度耦合非零，则至少有一个正权重，所以总积分严格小于完整谱积分。谱段两端漏掉的是仍非负的贡献，不能在无外推或补测时用部分面积直接等同于冻结与放松容量之差。

</div>

## 第二十一章

[返回第二十一章](21_capillary_chemical_shift_and_critical_droplet.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 机械平衡要求 $p_\ell-p_v=2\sigma/R=3/50$，而两线性支路的差为 $9(\mu-\mu_0)$，故 $\mu-\mu_0=1/150$。于是蒸气压增量为 $1/150$，液体压增量为 $10/150=1/15$。两者相减恰为 $9/150=3/50$；蒸气压升高，并没有和液压同幅升高。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 设 $w=2\sigma/R$ 和 $t=\mu_R-\mu_0$，则 $w=At+Bt^2/2+O(t^3)$。由 $A>0$ 得 $t=w/A+O(w^2)$，代到二次项中再解一次，
$$
t=\frac{w}{A}-\frac{B}{2A^3}w^2+O(w^3)
=\frac{2\sigma}{AR}-\frac{2B\sigma^2}{A^3R^2}+O(R^{-3}).
$$
所以 $B>0$ 时修正往下、$B<0$ 时往上，$B=0$ 时这一阶修正为零；这里的 $B$ 是两支路压强二阶导数的差，而不是任一相单独的压缩性。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 除去 $R=0$ 后，$\Omega=0$ 等价于 $\sigma-\Delta p R/3=0$，故 $R_0=3\sigma/\Delta p=\tfrac32 R_*$。在 $R_*<R<R_0$，自由能相对于全蒸气仍正，但 $\Omega'(R)=4\pi R(2\sigma-\Delta p R)<0$；由于系统已经站在能垒右侧，进一步增大半径是下降方向。这和比较当前位置是否已经低于全蒸气是两个问题。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** $\cos\theta$ 是一阶球谐，本征值为 $2$，故 (21.6) 给零。$(3\cos^2\theta-1)/2$ 是二阶轴对称球谐，本征值为 $6$；其单位球面平方积分为
$$
2\pi\int_{-1}^1 \left(\frac{3z^2-1}{2}\right)^2\,dz=\frac{4\pi}{5}.
$$
所以二阶变分为 $\sigma(6-2)4\pi/5=16\pi\sigma/5>0$。两种形变在一阶都不改变体积，但平移自由度与真正拉长成椭球的方向，具有不同的二阶代价。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 令 $C=(36\pi)^{1/3}$。等滴的总面积是 $k\,C(v/k)^{2/3}=k^{1/3}Cv^{2/3}$，为单滴的 $k^{1/3}$ 倍。若各滴体积为 $v_i$，记 $w_i=v_i/v$，则 $0\le w_i\le1$、$\sum_iw_i=1$，所以 $\sum_i w_i^{2/3}\ge\sum_iw_i=1$。乘 $Cv^{2/3}$ 即得所需不等式；只要有两份以上非零，就严格大于单滴面积。结论只比较这类球滴的面积，没有把位置熵或动力过程算进去。

</div>

## 第二十二章

[返回第二十二章](22_finite_vapor_reservoir_and_droplet_thresholds.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 有 $f_v''(n)=k_BT/n$，故
$$
G''(v)=\frac{(n_\ell-n_v(v))^2 k_BT}{(\mathcal V-v)n_v(v)},\qquad
K=\frac{(n_\ell-n_0)^2 k_BT}{\mathcal V n_0}.
$$
若粗略把剩余蒸气仍放满 $\mathcal V$，其密度变成 $(N-n_\ell v)/\mathcal V$，蒸气能对 $v$ 的导数只给 $-n_\ell\mu_v$，漏掉了 (22.1) 推出的 $+p_v$：这是容积少掉一份的贡献。该近似的 $K$ 也会误用 $n_\ell^2$ 代替 $(n_\ell-n_0)^2$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $v_c=1$，所以 $D_{\rm loc}=4$；$v_{\rm eq}=3^{3/4}$，所以 $D_{\rm eq}=2\cdot 3^{3/4}\approx4.5590$。由于 $4<9/2<2\cdot3^{3/4}$（后一个不等式可把正数除以二再取四次方验证），有一个局部稳定液滴，另有一个较小的极大点；但大的局部最小仍具有正的自由能差，不能赢过全蒸气。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 把 $b v^{-1/3}+Kv-D$ 视为 $v,K$ 的函数，在 $(v_0,0)$ 的 $v$ 偏导是 $-D/(3v_0)$，不为零；$K$ 偏导是 $v_0$。由隐函数定理，局部分支的导数是 $3v_0^2/D$，于是
$$
v_-(K)=v_0+\frac{3v_0^2}{D}K+O(K^2).
$$
根仍在随 $K\downarrow0$ 发散的 $v_c$ 左侧，故确是小体积分支。$K>0$ 的耗竭抵消部分凝结驱动力；要再次达到边际平衡，表面项必须比原来更小，也就是把临界核的体积稍向上推。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 记 $c_2=g''(v_c)=4K/(3v_c)>0$，令 $h=\sqrt{2\eta/c_2}$。在 $v=v_c+t$ 展开 $g(v)=D_{\rm loc}+c_2t^2/2+O(t^3)$，两根于是有 $t_\pm=\pm h+O(h^2)$：令 $t=h z$，在 $h=0$ 时满足 $z^2=1$，这两个根在缩放方程中都是简单根。对于新 $D$，积分 $\mathcal F_D'(v)=g(v)-D$ 给
$$
\mathcal F_D(v_c+t)-\mathcal F_D(v_c)=-\eta t+\tfrac{c_2}{6}t^3+O(t^4).
$$
代入两根并相减，小根极大值减大根极小值为
$$
\frac43\eta h+O(h^4)
=\frac43\sqrt{\frac{2}{c_2}}\,\eta^{3/2}+O(\eta^2).
$$
这个正量不是从 $v=0$ 出发需要爬过的整段能垒，而是刚出现的两个驻点之间的能差。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 正驻点满足 $D=\alpha S_d v^{\alpha-1}+Kv$。在它还是全蒸气等能点时，代入能量得 $(1-\alpha)S_d v^\alpha=Kv^2/2$，即 $Kv=2(1-\alpha)S_d v^{\alpha-1}$。其二阶导数为 $K-\alpha(1-\alpha)S_d v^{\alpha-2}=(1-\alpha/2)K>0$，所以所选的确是局部极小点。比例为
$$
\frac{Kv}{D}=\frac{2(1-\alpha)}{2-\alpha}=\frac{2}{d+1}.
$$
同时 $v^{2-\alpha}=2(1-\alpha)S_d/K$，若 $S_d$ 固定且 $K$ 与 $\mathcal V^{-1}$ 成正比，则 $v$ 与 $\mathcal V^{d/(d+1)}$ 成正比。在 $d=3$ 时分别给出 $1/2$ 和 $3/4$，与正文一致。

</div>

## 第二十三章

[返回第二十三章](23_spherical_cap_young_balance_and_heterogeneous_barrier.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** $\chi=\cos60^\circ=1/2$，所以 $H(\chi)=(1/2)^2(5/2)=5/8$，$\omega=5/32$。临界曲率半径和平面外的自由球一样，故球冠在该曲率下的体积比与能垒比都为 $5/32$。接触圆半径为 $R\sqrt{1-\chi^2}=R\sqrt3/2$，所以第三个比例是 $\sqrt3/2$，不是用体积比开三次根。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 两块壁面对的是同一个 $D$ 和 $\sigma$，临界曲率半径均为 $2\sigma/D$。两参数给出的形状系数分别为 $1/2$、$5/32$，所以第二块壁面的临界体积和能垒都是第一块的 $(5/32)/(1/2)=5/16$。第二块壁面上更易润湿，但形成临界核并不意味着它的球面更弯；减少的是同一支撑球上留下的那块球冠。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** $dc/d\theta=-\sin\theta$、$d^2c/d\theta^2=-\cos\theta$。用二阶链式法则，因 $E_c(\chi)=0$，在 $\theta=\theta_Y$ 只剩
$$
\frac{d^2 E}{d\theta^2}\bigg|_{\theta_Y}
=E_{cc}(\chi)\sin^2\theta_Y
=\frac{2\pi\sigma R(\chi)^2}{2+\chi}(1-\chi^2)>0 .
$$
与以 $c$ 为坐标的答案只相差非零的坐标变换平方；在端点 $\theta=0,\pi$，这个因子为零，不能未经检查照搬同一非退化论证。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** $\theta\downarrow0$ 时，$1-\cos\theta=\theta^2/2+O(\theta^4)$，$2+\cos\theta=3+O(\theta^2)$，故 $\omega=3\theta^4/16+O(\theta^6)$。又 $H(x)+H(-x)=4$，因此 $1-\omega(\cos\theta)=\omega(-\cos\theta)=\omega(\cos(\pi-\theta))$。在 $\theta\uparrow\pi$ 即得 $1-\omega=3(\pi-\theta)^4/16+O((\pi-\theta)^6)$。两端的首项都是四次，不是对角度线性开合。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 由 (23.6)，第二十二章的表面系数 $S$ 变成 $S\omega^{1/3}$，所以 $b=2S/3$ 也乘 $\omega^{1/3}$。固定 $K$ 时 $v_{\rm eq}=(b/K)^{3/4}$，故新等能体积乘 $\omega^{1/4}$；$D_{\rm eq}=2Kv_{\rm eq}$ 给同样的比例。这是在固定粒子库的耗竭下比较选出来的体积，不是先固定一个曲率半径再把自由球裁成球冠，后者才会直接乘 $\omega$。

</div>

## 第二十四章

[返回第二十四章](24_contact_line_tension_and_droplet_detachment_thresholds.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** $B_\chi'(\chi)=-A(\chi)\ne0$，所以 (24.2) 的较大根近 $\chi$ 的反解为
$$
c_+-\chi=-\frac{\lambda}{A(\chi)}+O(\lambda^2)
       =-\frac{\tau}{\sigma R_v A(\chi)}+O(R_v^{-2}).
$$
角度是反余弦，故 $\theta_+-\theta_Y=\tau/[\sigma R_v A(\chi)\sqrt{1-\chi^2}]+O(R_v^{-2})>0$ 对充分大的液滴成立。$A(\chi)$ 只由壁面的 Young 角确定，所以固定其它参数时首阶不足随体积的负三分之一次幂消失。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 在 $c=-1+\epsilon$，$H(c)=4-3\epsilon^2+\epsilon^3$，故 $R/R_v=1+O(\epsilon^2)$。因此 $A(c)=\sqrt{2\epsilon}+O(\epsilon^{3/2})$。不用线张力时，(23.3) 的固定体积面积导数在该端点有界，所以表面能改变是 $O(\epsilon)$。合起来
$$
e_\lambda(c)-e_\lambda(-1)=\frac{\lambda}{2}\sqrt{2\epsilon}+O(\epsilon).
$$
对固定正 $\lambda$，首项占优，给局部极小。它只比较某个很小的邻域；有限接触的另一个极小点仍可在更远处拥有较低的能量。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 代入 $U(-1/2)=-1/2+(3/4)(3/2)=5/8$，而 $U(c)=\chi$ 的解唯一，这就是 $c_{\rm loc}$。此处 $H=(3/2)^3=27/8$，于是 $A=2^{2/3}/\sqrt3$，所以
$$
\lambda_{\rm loc}=(5/8+1/2)\frac{2^{2/3}}{\sqrt3}
=\frac{9}{8}\frac{2^{2/3}}{\sqrt3}.
$$
它不是全局阈值：到这里内点的极小与极大已经合并，而定理 24.2 给出的等能交叉发生在严格更小的 $\lambda$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 中性壁半球有 $R/R_v=A(0)=2^{1/3}$，且零线能下界面能比为 $2^{-1/3}$。保留半球形状时，等能条件为
$$
2^{-1/3}+\tfrac12\lambda\,2^{1/3}=1,
\qquad \lambda_{\rm trial}=2^{2/3}-2^{1/3}>0 .
$$
在这个线能值和 $c=0$ 处，(24.1) 的导数严格为正；把 $c$ 稍微往负方向移即可继续降低能量，得到比无接触球更省能的球冠。因此全局等能尚未到达，$\lambda_{\rm eq}>\lambda_{\rm trial}$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 固定 $\sigma,\chi$ 时，两个无量纲阈值由同一个固定的曲线 $B_\chi$ 和能量比确定，不随 $\tau$ 改变。式 (24.4) 中两体积阈值均与 $\tau^3$ 成正比，故翻倍后都乘 $8$。比值为
$$
\frac{v_{\rm eq}}{v_{\rm loc}}
=\left(\frac{\lambda_{\rm loc}}{\lambda_{\rm eq}}\right)^3>1 .
$$
它只依赖给定的 Young 角；局部附着与全局偏好在不同的液滴尺寸上发生，在此模型中不会被同时翻倍的线能合并成同一个阈值。

</div>

## 第二十五章

[返回第二十五章习题](25_gravity_meniscus_and_young_contact_height.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1 解。** 两次对 $\varepsilon$ 求导，在零处得到
$$
 \frac{1}{\sigma}\left.\frac{d^2}{d\varepsilon^2}
       {\cal E}[h+\varepsilon v]\right|_{\varepsilon=0}
   =\int_0^\infty\left[
        \frac{(v')^2}{(1+h'^2)^{3/2}}+\frac{v^2}{\ell^2}\right]dx.
$$
根号项对斜率的二阶导数是 $(1+h'^2)^{-3/2}$；重力项的二阶导数给出 $\ell^{-2}$。墙能对 $h(0)$ 是线性的，因此即使 $v(0)$ 不为零，它对二阶也没有贡献。只要 $v$ 不是零函数，含 $v^2$ 的项就严格为正。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2 解。** 第一面墙 $k=1/2$，$h(0)=\ell\sqrt{2-\sqrt3}$、$h'(0)=-1/\sqrt3$。第二面墙 $k=-1/2$，$h(0)=-\ell\sqrt{2-\sqrt3}$、$h'(0)=1/\sqrt3$。方程在 $(h,p)\mapsto(-h,-p)$ 下保持，墙面数据和无穷远条件也一并变换。由定理 25.1 的唯一性，第二条曲线是第一条关于水平参考面的镜像。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3 解。** 对 $\theta\in(0,\pi)$，$\sin\theta=\sqrt{1-k^2}$。有
$$
 2(1-\sqrt{1-k^2})=k^2+k^4/4+O(k^6),\qquad
 h(0)/\ell=k+k^3/8+O(k^5).
$$
展开时 $\operatorname{sgn}(k)|k|=k$，所以两侧符号都正确。线性化取 $p\simeq h'$，得到 $h''=h/\ell^2$、$h'(0)=-k$。衰减解为 $\ell k e^{-x/\ell}$，只能给墙高的线性项，三次修正来自曲率与斜率间的非线性关系。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4 解。** 记 $h_0=h(0)>0$。由 $h'=-h b(h)$ 分离变量，所求距离是
$$
 x_{1/2}=\int_{h_0/2}^{h_0}\frac{ds}{s b(s)} .
$$
令 $z=s^2/\ell^2$，则 $0<z<2$。因 $1-z/4-(1-z/2)^2=z(3-z)/4>0$，且 $1-z/2>0$，可知 $b(s)>1/\ell$。故 $x_{1/2}<\ell\log 2$，不等号严格：非线性曲线在近墙部分的相对降幅比尾部指数形更快。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5 解。** 不润湿时 $p(0)=-k>0$，而 $p(\infty)=0$。所以 $\int_0^\infty h(x)dx=\ell^2[p(\infty)-p(0)]=\ell^2 k<0$。这是相对平面少掉的液体带符号面积。乘 $\Delta\rho g$ 后，因 $\Delta\rho g\,\ell^2=\sigma$，得到带符号超额重量每单位沿墙长度为 $\sigma k$，与墙处表面张力竖直分量同号、等大；负号分别表示少了重量和墙处向下的分量。若把坐标水平向左而不是向右取，坡度符号须变，但这个物理结论不变。

</div>

## 第二十六章

[返回第二十六章习题](26_parallel_plate_meniscus_area_and_width_asymptotics.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1 解。** $\cos(\pi-\theta_0)=-\cos\theta_0$，故 (26.2) 给出 $\int_0^L h\,dx=0$。若连续的 $h$ 处处非负而积分为零，就只能处处为零；可 $\theta_0\ne\pi/2$ 使 $p(0)=-\cos\theta_0\ne0$。同理不能处处非正。存在解时，它同时有高于和低于外部水位的部分。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2 解。** $B(3/5)=1-4/5=1/5$，故 $h_{\rm w}=\sqrt{7/5}$。式 (26.3) 中的被积函数严格介于其两个端点值 $1/h_{\rm w}$ 和 $1/m$ 之间（除去端点），因此
$$
   \frac{6}{5\sqrt{7/5}}<L<\frac65 .
$$
量纲在这里由 $\ell=1$ 选定。界的左端来自把整条右半曲线替换为最高的墙边值，右端则替换为最低的中心值。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3 解。** 由 (26.3)，$(h_{\rm w}-m)(h_{\rm w}+m)=2\ell^2B(k)$。用 $\mu=2\ell^2 k/L$ 写作
$$
 \frac{h_{\rm w}-m}{L}
   =\frac{B(k)}{k}\frac{\mu}{h_{\rm w}+m}.
$$
窄缝时两者与 $\mu$ 的相对误差都趋零，所以极限为 $B(k)/(2k)$。它严格为正；两处的相对高差虽趋零，绝对高差仍有与 $L$ 成正比的首项。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4 解。** 将 (26.5) 除以 $\overline h=2\ell^2 k/L$，得
$$
 m/\overline h=(L/\ell)e^{C_k} e^{-L/(2\ell)}(1+o(1))\longrightarrow0 .
$$
同时 $\log(m/\ell)=-L/(2\ell)+\log(2k)+C_k+o(1)$，所以所求极限为 $-1/(2\ell)$。把对数里的基准长度 $\ell$ 换为其他固定正长度只给对数加常数，除以 $L$ 后没有影响；如果连 $L,\ell$ 的长度单位一起更换，所报告的倒长度数值会按单位换算，物理衰减率不变。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5 解。** 右半区积分是
$$
 \int_{L/2}^L h(x)\,dx=\ell^2[p(L)-p(L/2)]=\ell^2 k ,
$$
左半区也一样。只有带符号面积相同，液面形状仍不同：在同一正 $k$ 下，双壁墙高的平方比单壁大 $m^2>0$，并且双壁曲线在距墙有限的位置取到正的最小值 $m$ 和零斜率；单壁曲线的零高度和零斜率只在无穷远极限达到。换宽度会改变 $m$，却不改变边界斜率给出的面积。

</div>

## 第二十七章

[回到本章习题](27_one_phase_stefan_melting_and_latent_heat_balance.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

写 $T(x,t)=F(\eta)$，则 $T_t=-\eta F'/(2t)$、$DT_{xx}=F''/(4t)$，故 $F''+2\eta F'=0$。又 $(e^{\eta^2}F')'=0$，所以 $F'=A e^{-\eta^2}$。由 $F(\lambda)-F(0)=-\Delta$，有 $A=-\Delta/\int_0^\lambda e^{-u^2}\,du$。这正是 (27.3) 温度分布的导数。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$\operatorname{erf}\lambda=(2/\sqrt\pi)(\lambda-\lambda^3/3+O(\lambda^5))$，乘 $e^{\lambda^2}=1+\lambda^2+O(\lambda^4)$ 得
$$
                     \mathrm{Ste}=2\lambda^2+\tfrac43\lambda^4+O(\lambda^6).
$$
记 $u=\lambda^2$。由 $u\sim\mathrm{Ste}/2$，代回 $u=\mathrm{Ste}/2-(2/3)u^2+O(u^3)$，得到 $u=\mathrm{Ste}/2-\mathrm{Ste}^2/6+O(\mathrm{Ste}^3)$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$s(t)=2\lambda\sqrt{Dt}$ 严格增加，故第一次达到 $a$ 的时刻 $t_a=a^2/(4\lambda^2D)$。对于相同 $\lambda,D$，$t_{2a}=4t_a$ 而不是 $2t_a$，因为长出的熔层会加长导热路径。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

(27.3) 的位置温度导数含 $e^{-\eta^2}$。在 $x=0$ 时为一，在 $x=s(t)$ 时为 $e^{-\lambda^2}$，故两热流之比是 $e^{-\lambda^2}$。由 (27.1) 和 (27.4)，它们分别是潜热增长率和总储热增长率；比例为常数，且两种累计值初始都为零，所以任意 $t>0$ 的累计潜热与总吸热之比也正是 $e^{-\lambda^2}$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

方程和边界数据在时间上没有显式改变，时间平移后对 $t>0$ 仍满足热方程和 Stefan 条件，$x=0$ 的温度也仍固定。但现在 $s(0)=2\lambda\sqrt{Dt_0}>0$，且这段液层在初始时已带有相似温度剖面。所以它是已有熔层的后续演化，不是原问题的未熔化初态。

</div>

## 第二十八章

[回到本章习题](28_two_phase_stefan_similarity_and_cold_side_heat.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

在固侧界面，
$$
 T_s'(s^+)=-\frac{\Delta_s e^{-d^2\lambda^2}}
                   {\sqrt{\pi D_s t}\operatorname{erfc}(d\lambda)}<0
$$
（当 $\Delta_s>0$）。所以 $q_s(s^+)=-\kappa_s T_s'(s^+)>0$，表示固侧从界面向右继续吸收热。用于熔化的量只能是液侧进来的正热流减去这份流向固侧的正热流。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

将 (28.3) 的右侧减左侧记为 $F(\lambda)$，在 $\lambda>0$ 严格下降。增加 $\Delta_\ell$ 会严格增加所有正 $\lambda$ 处的第一项，而其它项不变，所以新净差在旧根处严格为正，必须走到更大的 $\lambda$ 才过零。因此 $\lambda^{(2)}>\lambda^{(1)}$，固定 $t>0$ 时 $2\lambda^{(2)}\sqrt{D_\ell t}$ 也严格更大。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

对固定 $\lambda>0$，(28.3) 的净差在 $\Delta_s\downarrow0$ 时趋向单相净差。设单相根为 $\lambda_0$。在任意充分接近的两个正数 $\lambda_-<\lambda_0<\lambda_+$ 上，单相净差分别严格正和严格负；当 $\Delta_s$ 充分小，原净差保留同样符号，故正根被夹在两者之间。把两端逼近 $\lambda_0$，得根的连续极限。固相热流消失只需固体温差 $\Delta_s\to0$，并不需要消去其正的导热和热容量参数。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

任取固定 $\epsilon>0$，当 $\Delta_s$ 趋无穷，(28.3) 的右减左在 $\lambda=\epsilon$ 处趋负无穷。净差严格递减，故正根最终小于 $\epsilon$，所以 $\lambda\to0$。乘 $\lambda$ 后，左边趋零；第一项用 $\operatorname{erf}\lambda\sim2\lambda/\sqrt\pi$ 得极限 $\kappa_\ell\Delta_\ell/(2\sqrt{D_\ell})$。固侧的指数与余误差函数之比趋一。因此
$$
       \lambda\Delta_s\longrightarrow
                    \frac{\sqrt\pi\,\kappa_\ell\Delta_\ell\sqrt{D_s}}
                         {2\kappa_s\sqrt{D_\ell}}.
$$
这一极限只属于给定的常材料系数方程，不保证可以把现实材料真正冷到任意温度。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

错写时液侧在界面取焓 $L$，固侧在界面却仍取 $c_s\Delta_s$，所以移动边界只给 $(L-c_s\Delta_s)s'$。剩下的导热项不变，用 (28.1) 后错误总储热率为 $-\kappa_\ell T_\ell'(0)-c_s\Delta_s s'$。它少计了新熔化那一层原本已经从低温加热至熔点的显热。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 移动后仍是平界面，温度在 $z=\varepsilon b$ 处为零，在 $z=d$ 处为 $Gd$。精确温度是
$$
  u(z)=Gd\,\frac{z-\varepsilon b}{d-\varepsilon b}.
$$
所以实验室速度 $V=-MGd/(d-\varepsilon b)=-MG-\varepsilon MGb/d+O(\varepsilon^2)$。旧平面的速度为 $-MG$，因此一阶位移的速度是 $-MGb/d$，等于 $\sigma_d(0)b$。冻结时 $G<0$，离冷壁更近的平面凝固得更快。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 分界在 $q_c=2$，其余正因子与 $d>0$ 的选择无关。$P=2\pi$ 时允许正波数 $1,2,3,\ldots$，只有 $1$ 增长，$2$ 中性。$P=4\pi$ 时允许正波数 $1/2,1,3/2,2,\ldots$，前三者增长，$2$ 中性。两种情形下所有大于 $2$ 的模式都衰减。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 对 $q>0$，增长率为 $\sigma(q)=2(12q-q^3)$，故临界值为 $q_c=\sqrt{12}$. 导数 $2(12-3q^2)$ 在 $q=2$ 变号，从正变负，故连续波数上的最快模式为 $q_*=2$，最大增长率是 $2(24-8)=32$。在 $q_c$ 处反而没有一阶增长。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 取相同基准梯度，温度的固定坐标扰动在下边界为 $w_k(0)=-(G+\gamma q^2)h_k-\beta h_k'$。热流因子给 $h_k'=-Mw_k'(0)=M m_d(q)w_k(0)$。两式合起来得到
$$
 (1+\beta M m_d(q))h_k'=-M m_d(q)(G+\gamma q^2)h_k .
$$
高波数下 $m_d(q)\sim q$，无动力学温差时的主项是 $-M\gamma q^3$；固定 $\beta>0$ 时分母多出 $\beta Mq$ 的主项，变为 $-\gamma q^2/\beta$。分母始终为正，增长模式不会变成衰减模式。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 由 $(vv')'=(v')^2+vv''=(v')^2+q^2v^2$，两端求差得到等式。$a\ne0$ 而 $v(d)=0$，所以该积分严格为正，即 $-v'(0)/a>0$。固定 $q>0$ 时，$\frac{d}{dd}[q\coth(qd)]=-q^2/\sinh^2(qd)<0$；减小 $d$ 增大热流因子，让同一模式的增长或衰减更快，但不改变 $-(G+\gamma q^2)$ 的符号。临界模式仍然中性。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 三维球外调和径向场为 $-\theta+C/r$。用 $u(R)=-2\gamma/R$ 得 $C=\theta R-2\gamma$，故 $-Mu'(R)=M(\theta/R-2\gamma/R^2)$。平衡条件给 $R_c=2\gamma/\theta$，半径速度函数的导数在该处为
$$
 M\left(-\frac{\theta}{R_c^2}+\frac{4\gamma}{R_c^3}\right)
   =\frac{2M\gamma}{R_c^3}.
$$
式 (30.3) 在 $\ell=0$、$R'=0$ 时也是这个值。正号说明平衡半径两侧初始偏差会被放大，不是形状不圆的证据。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 新球面满足 $|r\omega-\varepsilon a|^2=R^2$。若 $r=R+\varepsilon f+O(\varepsilon^2)$，一阶向下比较得到 $2Rf-2R\,a\cdot\omega=0$，即 $f=a\cdot\omega$。这是 $\ell=1$ 的球谐函数，$-\Delta_{S^2}f=2f$，代入 (30.2) 正得到零曲率变化，与平移不改曲率吻合。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** $\ell=2$ 给绝对速率 $R'/R-12M\gamma/R^3$；由 (30.1) 代入 $R'/R=M(\theta R-2\gamma)/R^3$，绝对增长的条件是 $\theta R>14\gamma$，即 $R>7R_c$。相对速率总是 $-12M\gamma/R^3$。当 $R=8R_c$ 时 $\theta R=16\gamma$，绝对速率为 $+2$ 个 $M\gamma/R^3$，相对速率为 $-12$ 个 $M\gamma/R^3$。这是球整体长得比凸起高度还快，不是两种速度符号互相矛盾。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 对 $\ell\ge1$，令 $w=a r^\ell+b r^{-\ell-1}$。由 $w'(B)=0$ 得 $b/a=\ell B^{2\ell+1}/(\ell+1)$；代入计算 $-w'(R)/w(R)$，将分子分母同除以 $bR^{-\ell-1}$，便得到
$$
 \frac{\ell+1}{R}\,
 \frac{1-(R/B)^{2\ell+1}}{1+\frac{\ell+1}{\ell}(R/B)^{2\ell+1}}.
$$
对 $\ell=0$，$w=a+b/r$，外壁绝热使 $b=0$，内外导数都为零。$B=2R,\ell=2$ 时，除以无界因子 $3/R$ 得 $(1-1/32)/(1+3/64)=62/67$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 绝热外壁无净热流，所以 $\int_\Gamma V_n=0$，即使阳面有流出、阴面有流入也不改变总固体体积。面积导数为 $-(M/\gamma)\int_{\Omega_\ell}|\nabla u|^2dx$，故只要 $\nabla u$ 不是处处为零就严格小于零；光滑性保证非零处附近有正的能量。热场梯度处处为零且液区连通，便有 $u$ 恒定。这样 $V_n=-M\partial_{\boldsymbol n}u=0$，界面温度条件同时给出 $H=-u/\gamma$ 在界面各点相同。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

热端失去 $J$，冷端得到 $J-P$，故总熵变化率为 $(J-P)/T_c-J/T_h=X_T J-P/T_c$。因 $P=VI=-T_cX_e I$，正好是 $X_TJ+X_e I$。只要 $J>0$，$\dot S\ge0$ 给 $P/J\le T_cX_T=\eta_C$。若 $q<1$，$L$ 正定，$X_T>0$ 给非零力，从而 $\dot S>0$，发电状态下严格小于 Carnot。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

短路 $X_e=0$ 时 $J=cX_T$，故热导系数为 $c/T_c^2$。开路 $I=0$ 时 $X_e=-bX_T/a$，所以 $J=(c-b^2/a)X_T$，热导为 $K_0=(c-b^2/a)/T_c^2$。开路电压 $-T_cX_e$ 的一阶温差系数为 $b/(aT_c)$；在等温时 $I=-(a/T_c)V$，电导大小 $G=a/T_c$。于是
$$
 \frac{GS^2T_c}{K_0}
     =\frac{b^2}{ac-b^2}=\frac{q^2}{1-q^2}.
$$
除 $b=0$ 外，开路热导严格低于短路热导。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$q^2=16/25$，$u=3/5$。最大效率比是 $(1-u)/(1+u)=1/4$，在 $y=5/8$，故 $R_L/R_{\rm int}=(5/8)/(3/8)=5/3$。最大功率点在 $y=1/2$，其效率比是 $(16/25)/(4-32/25)=4/17$，$R_L/R_{\rm int}=1$。最高效率点的功率比为 $4(5/8)(3/8)=15/16$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$q=b/\sqrt{ac}$ 在 $L\mapsto2L$ 下不变，因此 $\mathcal Z$、两个最优的 $y$ 和相应归一效率都不变。功率前因子 $b^2/a$ 变为原来的二倍，故最大功率加倍。$R_{\rm int}=T_c/a$ 减半，最大功率所用匹配负载也减半；最高效率点的实际负载也同时减半而其归一比保持。这里改变的是导通量尺度，而不是耦合相对强弱。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

$q=1$ 时 $J=cX_T(1-y)$，$P=T_c c X_T^2 y(1-y)$，故在 $0<y<1$ 有 $\eta/\eta_C=y$。以正功率逼近 $\eta_C$ 需要 $y\uparrow1$，届时 $P\to0$ 且 $J\to0$，不能在端点将二者之比直接取为某个有限状态的效率。$y=1/2$ 的功率最大，对应 $\eta_C/2$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

并联矩阵为 $\operatorname{diag}(2a,2c)$。两逆矩阵的和为 $\operatorname{diag}(2c,2a)/(ac-b^2)$，串联矩阵则为 $\operatorname{diag}((ac-b^2)/(2c),(ac-b^2)/(2a))$。两种矩阵的交叉元都为零，故 $q=0,\mathcal Z=0$；它们的同通道导通量却一般不同。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

一对的矩阵是 $\begin{pmatrix}1&s\\s&1\end{pmatrix}$，其中 $0\le s<1$。它的逆为 $(1-s^2)^{-1}\begin{pmatrix}1&-s\\-s&1\end{pmatrix}$；分别按两个对角元的平方根归一后，交叉项恰是 $-s$。若两个通道维数不等，奇异值分解未配对的坐标为孤立单位元，不产生交叉项，其倒数仍是自己，故最大归一耦合仍由原有的 $s$ 决定。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

设 $u_s=0,u_t=U$。由于所有边的矩阵相同且可逆，两节点方程可先消去 $L$，成 $3u_u-u_v=U,\ 3u_v-u_u=U$。相减给 $u_u=u_v=U/2$，桥边上两个流都为零。测量端的流为 $L(U-u_u)+L(U-u_v)=LU$，因此等效矩阵正好为 $L$，耦合和品质因数均不变。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

记保留坐标为 $P$、消去坐标为 $I$。极小化给 Schur 补 $M_{\rm new}=M_{PP}-M_{PI}M_{II}^{-1}M_{IP}$，且 $M_{\rm new}^{-1}=(M^{-1})_{PP}$。后者只在原来的两组内各取子坐标，所以依据 (32.1) 的向量支撑限制，其耦合不超过 $\varkappa(M^{-1})$。再用两次求逆不变性，就有 $\varkappa(M_{\rm new})\le\varkappa(M)$。这个证明不涉及每组的维数，只要求保留下来的还是原通道中的坐标；整个通道若不保留，交叉响应直接消失。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

先串联：
$$
 L_1^{-1}+L_2^{-1}
  =\begin{pmatrix}5/3&-1/3\\-1/3&11/12\end{pmatrix},
 \qquad
 L_{12}=\begin{pmatrix}11/17&4/17\\4/17&20/17\end{pmatrix}.
$$
再和直连边并联，有
$$
 L_{\rm eff}=\begin{pmatrix}28/17&-1/68\\-1/68&37/17\end{pmatrix},
 \qquad |q_{\rm eff}|=\frac{1}{4\sqrt{28\cdot37}} .
$$
单边最大 $|q|$ 为 $L_1$ 的 $1/2$；另两条为 $0$ 与 $1/4$。此处两条路径的交叉项符号相反，端口耦合的绝对值远小于最大边耦合，且端口的耦合号甚至与最强耦合边相反。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1　解。** $\theta=1/4$、$G=1$ W/K，故 $r_P=1/2$。从 (33.4) 得 $Q_h=200$ W，$Q_c=r_PQ_h=100$ W，$P=100$ W，$\eta=1/2$。由接触式 $X=400-Q_h/2=300$ K，$Y=100+Q_c/2=150$ K。接触面各自产生 $200(1/300-1/400)=1/6$ W/K、$100(1/100-1/150)=1/3$ W/K，总为 $1/2$ W/K，与 $100/100-200/400=1/2$ W/K 相符。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2　解。** 在正的温度分母条件下，
$$
 \frac{T_h}{1+S_0/G_h}>\frac{T_c}{1-S_0/G_c}
 \quad\Longleftrightarrow\quad
 S_0<\frac{T_h-T_c}{T_h/G_c+T_c/G_h}.
$$
该上限严格小于 $G_c$，所以分母为正不再另加限制。下端是 $S_0\to0$，$X-Y\to T_h-T_c$，但 $Q_h=S_0X\to0$；上端是 $X-Y\to0$，$S_0$ 趋向严格正的常数，$Q_h$ 仍为正。第二种没有功主要因为两内部温度没有差，而不是没有热可传。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3　解。** $P_{\max}$ 与 $G$ 成正比，所以在预算约束下最小化 $1/G=G_h^{-1}+G_c^{-1}$。Cauchy–Schwarz 给
$$
 B(G_h^{-1}+G_c^{-1})\ge(\sqrt{a_h}+\sqrt{a_c})^2.
$$
等号要求 $\sqrt{a_h}G_h=\sqrt{a_c}G_c$，故 $G_h/G_c=\sqrt{a_c/a_h}$，$G_{\max}=B/(\sqrt{a_h}+\sqrt{a_c})^2$。这改动了功率值与最优的接触温度，但 $r_P=\sqrt\theta$ 只读热库比值，因此最大功率点的效率不变。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4　解。** $1-\sqrt{1-\eta_C}=\eta_C/2+\eta_C^2/8+\eta_C^3/16+O(\eta_C^4)$。据 (33.5) 平方得
$$
 p_{\max}=\eta_C^2/4+\eta_C^3/8+O(\eta_C^4),\qquad
 \frac{\eta(P_{\max})}{\eta_C}=\frac12+\frac{\eta_C}{8}+O(\eta_C^2).
$$
固定 $T_h,G$ 时 $\eta_C=(T_h-T_c)/T_h$，故效率本身与温差同阶，功率是温差二阶，更快消失。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5　解。** 两根的和为 $1+\theta-p_0=25/24$，乘积为 $1/4$，所以 $r_-=3/8$、$r_+=2/3$。相应 $(\eta,Q_h/(G T_h))$ 分别为 $(5/8,1/3)$ 和 $(1/3,5/8)$，两项的乘积在每条支上同为 $5/24$。最大功率时 $r=1/2$，效率和无量纲吸热均为 $1/2$，产生 $p_{\max}=1/4$。要在相同的较低功率下省热，应取第一支。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1　解。** 此时 $A=1,B=1/16$，最佳 $D=1/4$，故 $r_\eta=(1/4+1/4)/(5/4)=2/5$，并有 $\eta_\ell^{\max}=(1-1/4)^2/(5/4)^2=9/25$。此处 $p=(3/5)(1-5/8)=9/40$。最大功率在 $r_P=1/2$、$p_{\max}=1/4$，热端总输入的无量纲值是 $1-\theta/r_P+\ell=3/4$，故该点效率为 $1/3<9/25$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2　解。** 热库熵变化为
$$
 \dot S_{\mathrm{tot}}
  =\frac{Q_c+J_\ell}{T_c}-\frac{Q_h+J_\ell}{T_h}
  =\frac{(1-\theta)(Q_h+J_\ell)-P}{T_c},
$$
第二个等号用到 $Q_c=Q_h-P$。旁路相对原工作点增加 $\dot S_\ell=J_\ell(1/T_c-1/T_h)>0$（$J_\ell>0$），保持输出 $P$ 不变，仅增加效率分母。故任一正功率工作点只要存在漏热，$\eta_\ell$ 就严格小于无漏热时的 $P/Q_h$；上述非负熵产也给整机 Carnot 界。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3　解。** 在小 $\ell$ 时，$\sqrt{\ell\theta(1+\ell-\theta)}=\sqrt{\theta\eta_C\ell}+O(\ell^{3/2})$。将其代回 $r_\eta$，用 $(1+\ell)^{-1}=1+O(\ell)$ 得第一式。最高效率的分子展开为 $\eta_C-2\sqrt{\theta\eta_C\ell}+O(\ell)$，除以 $(1+\ell)^2=1+O(\ell)$ 不改到平方根阶。设 $\delta=r_\eta-\theta$，则
$$
 p(r_\eta)=\frac{(\eta_C-\delta)\delta}{\theta+\delta}
 =\frac{\eta_C^{3/2}}{\sqrt\theta}\sqrt\ell+O(\ell).
$$
所以最高效率在漏热去零时趋近 Carnot，但同一工作点的功率趋零。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4　解。** 在 $r_\eta$ 的分子、分母同时除以 $\ell$ 即得 $r_\eta\to\sqrt\theta$。对效率，平方根分子先提去 $\sqrt\ell$，得到 $\ell\eta_\ell^{\max}\to(1-\sqrt\theta)^2$。也可以写 $\ell\eta_\ell(r)=p(r)/(1+(1-\theta/r)/\ell)$。在 $[\theta,1]$ 上，分母一致趋向一，所以经倍率归一后的目标函数一致趋向 $p(r)$。后者只有一个最大点 $\sqrt\theta$，因此高漏热时省热与出力趋向同一位置，却都无法让未经倍率归一的效率保持非零。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5　解。** 写 $b=1-\sqrt\theta>0$。最大功率点的 $p=b^2$、无量纲机芯吸热为 $b$，故效率为 $b^2/(b+\ell)$。阈值条件等价于
$$
         0\le\ell\le b^2/\eta_{\min}-b .
$$
当 $\eta_{\min}>b$，右端为负，即使 $\ell=0$ 也做不到；若 $\eta_{\min}=b$，只允许零漏热。若低于 $b$，允许的漏热为上述有限区间，不必因此改变最大功率的设定点。

</div>

## 第三十五章

[返回第三十五章](35_brownian_harmonic_protocols_and_gaussian_dissipation.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

两个线性方程的平衡点分别为 $b/\kappa$ 与 $\vartheta/\kappa$，积分得到
$$
 m(t)=\frac b\kappa+\left(m_0-\frac b\kappa\right)e^{-\kappa t/\zeta},
 \qquad
 s(t)=\frac{\vartheta}{\kappa}+
       \left(s_0-\frac{\vartheta}{\kappa}\right)e^{-2\kappa t/\zeta}.
$$
均值的弛豫时间为 $\zeta/\kappa$，方差的为 $\zeta/(2\kappa)$，后者快一倍（时间常数为一半）。标准差是方差的正平方根，一般不是一个正好指数衰减的变量；靠近平衡时它的偏差和方差偏差成正比。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

对高斯 $p$，$\int x p=m$、$\int x^2p=m^2+\sigma^2$、$\int p\log p=-\log(\sqrt{2\pi e}\,\sigma)$。所以
$$
 \mathcal F=\frac{\kappa}{2}(m^2+\sigma^2)-bm+c
             -\vartheta\log(\sqrt{2\pi e}\,\sigma).
$$
瞬时切换中 $m,\sigma$ 全固定，故 $\Delta\mathcal F=\frac12\Delta\kappa(m^2+\sigma^2)-m\,\Delta b+\Delta c=\int p\,\Delta U\,dx$。这里 $p$ 是跳变前后共用的分布，不是用新参数重新算的 Gibbs 分布；随后若任其弛豫，分布才开始改变。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

最佳分布均值 $m(t)=Lt/\tau$。保持宽度要求 $\kappa=\vartheta/\sigma^2$，反解恒定力为
$$
 b(t)=\kappa Lt/\tau+\zeta L/\tau.
$$
因此势中心从 $0$ 跳到偏移 $\zeta L/(\kappa\tau)$，内段与粒子均值匀速同行；末端其位置为 $L+\zeta L/(\kappa\tau)$，要跳回 $L$。两次跳幅带符号分别为 $\zeta L/(\kappa\tau)$ 和其相反数。由 (35.6)，不可逆功为 $\zeta L^2/\tau$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

在任意耦合下
$$
 \mathbb E(X_1-X_0)^2=(m_1-m_0)^2+\sigma_1^2+\sigma_0^2
                       -2\operatorname{Cov}(X_0,X_1).
$$
协方差至多为 $\sigma_0\sigma_1$，当 $X_1=m_1+\sigma_1(X_0-m_0)/\sigma_0$ 时达到。故最小平方搬运距离是 $(m_1-m_0)^2+(\sigma_1-\sigma_0)^2$。以同一个标准正态随机变量 $Z$ 写 $X_j=m_j+\sigma_j Z$，匀速插值给 $X_r=m_r+\sigma_r Z$（$0\le r\le1$），因此中间高斯的均值和标准差都匀速改变。它匹配真实受控扩散的分布路径，而不是说真实的单条 Brown 轨迹也是匀速直线。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

连续的端点控制在平衡时满足 $b=\kappa m$、$\kappa=\vartheta/\sigma^2$，由 (35.4) 两端必有 $\dot m=\dot\sigma=0$。若端点不同，(35.8) 的等号需要非零常速度，不能同时满足该条件。取任意 $0<\delta<\tau/2$，令连续函数 $\chi_\delta$ 在起始 $\delta$ 时间内从 $0$ 线性增至 $1$，中间为 $1$，最后 $\delta$ 时间线性降至 $0$。其积分为 $\tau-\delta$，平方积分为 $\tau-4\delta/3$。令 $m,\sigma$ 各自的速度为其总变化乘 $\chi_\delta/(\tau-\delta)$，两端位置和速度正好满足条件，$\sigma$ 保持正，按 (35.7) 反解得到连续控制。代 (35.6) 得
$$
 \mathcal W_{\mathrm{irr}}
 =\zeta\big[(m_1-m_0)^2+(\sigma_1-\sigma_0)^2\big]\,
    \frac{\tau-4\delta/3}{(\tau-\delta)^2}.
$$
令 $\delta\downarrow0$ 即趋向 (35.8)。这里未强加非负刚度，所以每条这样的路径均允许。

</div>

## 第三十六章

[返回第三十六章](36_nonnegative_stiffness_fastest_expansion_and_clipped_optimum.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$\tau_{\min}=(4-1)/2=3/2,\ \tau_*=2$，给定时间在两者之间。由 (36.3)，
$$
 \sigma_c=1+\sqrt{2(13/8-3/2)}=\frac32,\qquad
 v_c=\frac23,\qquad t_c=\frac34 .
$$
第二段历时 $7/8$，正好将方差从 $9/4$ 扩至 $4$。最小宽度耗散除以 $\zeta$ 为 $1/3+\log(4/3)\simeq0.6210$；未约束匀速下界是 $8/13\simeq0.6154$。前者严格更大，因为匀速路径末端要求 $\dot\sigma=8/13>D/\sigma_1=1/2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

初端平衡 $\kappa_0\sigma_0^2=\vartheta$，第一步移去势做功 $-\kappa_0\sigma_0^2/2=-\vartheta/2$。自由扩散连续段势恒为零，不做外部功；末端分布方差为 $\sigma_1^2$，加回 $\kappa_1$ 做功 $\kappa_1\sigma_1^2/2=\vartheta/2$。总功为零。配分函数 $Z_j=\sqrt{2\pi\vartheta/\kappa_j}=\sqrt{2\pi}\,\sigma_j$，所以 $\Delta F=-\vartheta\log(\sigma_1/\sigma_0)$。不可逆功是
$$
 \mathcal W-\Delta F=\vartheta\log(\sigma_1/\sigma_0)>0.
$$
这与 (36.4) 的最短时间极限一致；势为零并不意味着概率流的熵产生也为零。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

在中间段将 (36.4) 写成
$\mathcal D_\sigma=\zeta D[1-\sigma_0/\sigma_c+\log(\sigma_1/\sigma_c)]$。
用 $d\tau/d\sigma_c=(\sigma_c-\sigma_0)/D$，得
$$
 \frac{d\mathcal D_\sigma}{d\tau}
 =-\frac{\zeta D^2}{\sigma_c^2} .
$$
所以 $\tau_{\min}$ 的右导数为 $-\zeta D^2/\sigma_0^2$。在 $\tau_*$ 处左导数为 $-\zeta D^2/\sigma_1^2$；长时间公式的右导数 $-\zeta(\sigma_1-\sigma_0)^2/\tau_*^2$ 也恰是这个数。切换进入受限区时，最优值和其一阶时间导数都连续。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$\kappa>0$ 几乎处处意味着 $\sigma_1^2-\sigma_0^2=2D\tau-(2/\zeta)\int\kappa\sigma^2dt<2D\tau$，故 $\tau=\tau_{\min}$ 不可达。中间区间的原最优路径有一整段 $\kappa=0$，不能取到原最优值。不过对足够小的 $\eta>0$ 要求 $\kappa\ge\eta$，上限速度改为 $g_\eta(s)=D/s-(\eta/\zeta)s$，在端点区间内为正。取速度 $\min(c_\eta,g_\eta(s))$，通过调 $c_\eta$ 令全程时间等于 $\tau$：当 $\eta\downarrow0$，最快时间 $\int ds/g_\eta$ 趋于 $\tau_{\min}<\tau$，而选取的速度常数趋零时全程时间趋于无穷。根可取得；在中间区间里，连续且在有效部分严格递减的时间函数给 $c_\eta\to v_c$，故耗散积分 $\zeta\int\min(c_\eta,g_\eta(s))ds$ 趋于 (36.4)。因此原值仍是下确界。

若 $\tau>\tau_*$，匀速路径全程刚度为正，最小值可取。若 $\tau=\tau_*$，匀速路径仅在到达末端的内段极限落到零，开区间内刚度仍正，允许最后切换回平衡刚度，故在「几乎处处」的条件下仍然可取。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

令 $J=(\sigma_1^2-\sigma_0^2)/\tau>0$。方差匀速给 $\dot\sigma=J/(2\sigma)$，所需刚度是 $\zeta(D-J/2)/\sigma^2$，在 $\tau\ge\tau_{\min}$ 时非负。耗散为
$$
 \zeta\int_0^\tau\dot\sigma^2\,dt
 =\zeta\int_{\sigma_0}^{\sigma_1}\frac{J}{2s}\,ds
 =\frac{\zeta J}{2}\log\frac{\sigma_1}{\sigma_0}.
$$
$\tau=\tau_{\min}$ 时 $J=2D$，它就是唯一的最快自由扩散。$\tau>\tau_{\min}$ 时 $J<2D$，此路径速度严格小于扩散上限且在整个内段缓慢下降，不含任何正长度的匀速标准差区间；而最优路径总有这样一段。由定理 36.1 的等号唯一性，方差匀速此时严格多耗功。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

用 (37.3) 得 $b=x_r^2/4-1$，而 $x_r>2$，故 $x_r=2\sqrt{1+b}$。温度关系为 $x_r=\Delta/(k_{\mathrm B}T_*)$，所以
$$
 \Delta=2k_{\mathrm B}T_*\sqrt{1+b},\qquad
 r=e^{2\sqrt{1+b}}\frac{\sqrt{1+b}-1}{\sqrt{1+b}+1}.
$$
当 $b=3$ 时 $x_r=4$，$r=e^4/3$。这里从连续参数模型反演出了一个正实数简并比；若要求它严格来自整数简并数，$e^4/3$ 实际为无理数（$e^4$ 超越），所以精确的 $b=3$ 与有限整数简并数模型不兼容。但作为实验近似参数，或 $r>0$ 的数学连续族中的例子，该反演公式有效。不能为该精确值强行指定一对正整数状态数。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

由 (37.4)，$0<dx_r/d\log r<1$，因为 $x_r>2$。在 $\log r_1$ 至 $\log r_2$ 上积分可得所求严格不等式。由 $T_r=\Delta/(k_{\mathrm B}x_r)$，
$$
 \frac{d\log T_r}{d\log r}=-\frac{1}{x_r}\left(1-\frac4{x_r^2}\right).
$$
当 $r\downarrow0$ 时，$x_r\to2$ 且括号趋零，所以对简并比的对数灵敏度趋零，同时 $T_r\to\Delta/(2k_{\mathrm B})$。然而此时峰高也趋于零，并不意味着有一个易于测量的非零峰。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

能量方差是 $\Delta^2p(1-p)$。$p=r/(e^x+r)$ 随 $x>0$ 严格递减。若 $r>1$，$p$ 在 $x=\log r$ 处等于 $1/2$，此处方差最大为 $\Delta^2/4$；对应归一化热容为 $(\log r)^2/4$。在热容峰处由 (37.3) 知 $r<e^{x_r}$，所以 $x_r>\log r$，而温度与 $x$ 成反比，故方差峰温更高。若 $0<r\le1$，$x>0$ 时 $p<1/2$，方差随 $x$ 严格递减，在 $\beta\downarrow0$ 的极限取得上确界 $\Delta^2 r/(1+r)^2$，正逆温度区间内没有达到这个值的最大点。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

取 $L>1$。联合能级为 $0,\Delta,L\Delta,(L+1)\Delta$，每级简并数为 $1$。独立能量相加，配分函数分解为 $(1+e^{-x})(1+e^{-Lx})$（$x=\beta\Delta$），故总归一化热容
$$
 \mathcal C(x)=F_1(x)+F_1(Lx).
$$
在固定紧正 $x$ 区间上，第二项及其前两阶导数指数趋零（微分只增添 $L$ 的幂）；在 $x=y/L$ 的尺度上，第一项 $F_1(y/L)$ 及其前两阶 $y$ 导数均趋零，因为 $F_1$ 在零点光滑且 $F_1(0)=0$。因此两尺度分别连同两阶导数一致收敛到 $F_1$。利用命题 37.1 的非退化峰，在峰附近取导数异号且二阶导数负的小区间，证明每个尺度上足够大 $L$ 时都有严格极大点。两区间变回 $x$ 后分别在 $x_1$ 与 $x_1/L$ 附近，不会重叠；两个峰高均趋于 $F_1(x_1)$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

依照 (37.7)，三个简并比依次是 $2/1=2$、$3/(1+2)=1$、$12/(1+2+3)=2$。故选取定理构造的三个峰随 $L\to\infty$ 满足
$$
 T_1\sim\frac{\Delta}{k_{\mathrm B}x_2},\qquad
 T_2\sim\frac{L\Delta}{k_{\mathrm B}x_1},\qquad
 T_3\sim\frac{L^2\Delta}{k_{\mathrm B}x_2}.
$$
它们的 $C/k_{\mathrm B}$ 极限依次为 $x_2^2/4-1$、$x_1^2/4-1$、$x_2^2/4-1$。故第一峰和第三峰的极限高度相同且高于第二峰；第三个能级的绝对简并数 $12$ 并没有直接决定更高的峰，因为此时它与下面全部已近合并的 $6$ 个状态比较。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

由 (38.3) 知 $\log(1+r)=\log4$，故 $r=3$。若基态简并数为 $5$，则激发简并数为 $15$。若没有基态数据，$(g_0,g_1)=(1,3)$、$(2,6)$ 都满足同一个相对简并比。事实上对这个模型，任意 $(m,3m)$（正整数 $m$）的热容函数完全相同，这是整体计数的不唯一性。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

令
$$
 A(\beta)=\log(1+e^{-\beta\Delta})+\log(1+3e^{-2\beta\Delta}).
$$
直接求导验证 $A''=\mathcal C(\beta)/\beta^2$，且 $A$、$A'$ 在 $\beta\to\infty$ 时趋零，故由 (38.2) 它就是归一化配分函数的对数。指数化并展开得到
$$
 \widetilde Z=(1+e^{-\beta\Delta})(1+3e^{-2\beta\Delta})
 =1+e^{-\beta\Delta}+3e^{-2\beta\Delta}+3e^{-3\beta\Delta}.
$$
能级间隔（包含基态）为 $0,\Delta,2\Delta,3\Delta$，相对简并数为 $1,1,3,3$。这个谱可以由两个独立两能级系统实现，但热容测量没有给出状态空间的子系统结构和相互作用形式；一个单独具有此能谱及简并数的模型也产生同样的热容。分解的一种实现不等于物理实现的唯一性。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

相对简并数 $r_1=6/2=3$，首个间隔为 $\epsilon_1=\Delta$，故 (38.5) 的两个极限分别为 $\Delta$ 和 $3\Delta^2$。只保留前两级并不改变这两个量，说明极低温的首项只能识别最小激发间隔与其简并比例。然而完整三能级模型的 $\int_0^\infty C(T)dT/T$ 等于 $k_{\mathrm B}\log((2+6+7)/2)=k_{\mathrm B}\log(15/2)$，截断后的两能级模型为 $k_{\mathrm B}\log4$，不同。两者并不具有同样的完整温度曲线。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

代入 $g_0=d=1,B=1,\beta_0=1,L=10$，条件 $\beta_0 L\ge2$ 满足，故
$$
 \sup_{\beta\ge1}|\mathcal C_{\mathrm b}-\mathcal C_{\mathrm a}|
 \le101e^{-10}\approx0.004585<0.01.
$$
因此只在该窗口观察归一化热容，且逐点误差容许 $0.01$ 时，存在这样的两种模型，其整段理论曲线差异就在误差容许范围内，不能保证区分。例如将基准曲线视为观测数据，则两模型都与该容许误差相容。它并不证明任何观测方案都不能区分两个模型：重复观测降低随机误差、依靠独立谱观测、或者进入更高温度窗口仍可能有效。更不能由误差界推出两个精确曲线完全相同。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

有限指数和 $Z(\beta)$ 在实轴上实解析，并且在 $\beta>0$ 上严格正，因此在每个正点附近它的倒数及对数都是实解析。于是 $\beta^2(\log Z)''$ 实解析。两个模型之差在正半轴也是实解析函数；它在某个非空开子区间上恒零，由连通区间上的实解析恒等定理，在整个 $\beta>0$ 上恒零。这使定理 38.2 仍适用，全部间隔和相对简并数相同。

定理 38.5 说的是两个不同模型的曲线能够任意接近，不是它们精确相等。实解析延拓的唯一性并不自动给出对观测误差的稳定性。两条结论分别对应严格等式及近似数据，因此一致。

</div>

## 第39章　为什么谐振子各自难以被激发，一块低温晶体的热容却能呈现幂律

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

取 $x=\omega/T$。由 (39.3)，$\mathcal C(x)/(x^2\exp(-x))\to1$，而 $\mathcal C(2x)/(x^2\exp(-x))\sim4\exp(-x)\to0$。所以总热容除以上述量趋于一。高温时 $x\to0$，每模态的权重趋于一，故总热容趋于二。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$d=1$ 时 $G=M/\Omega$ 且 $\Gamma(3)=2,\zeta(2)=\pi^2/6$，故低温系数为 $M\pi^2/(3\Omega)$。由 (39.7)，$C_1/M=1-\Omega^2/(36T^2)+O(T^{-4})$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

换元后两项分别为 $GT^d\int_0^{\Omega/T} x^{d-1}\mathcal C(x)dx$ 与 $HT^{d+2}\int_0^{\Omega/T}x^{d+1}\mathcal C(x)dx$。由定理 39.2 得全上限均为无穷时对应积分值。第一项截断误差绝不可以只从定理 39.2 写成 $o(T^d)$ 就认为够用。实际对于 $\Omega/T\ge1$，尾积分至多常数倍 $\int_{\Omega/T}^\infty x^{d+1}\exp(-x)dx$，整数次分部积分给一个次数 $d+1$ 的多项式乘 $\exp(-\Omega/T)$。所以乘 $T^d$ 后比任意固定正的 $T$ 幂次都小，尤其为 $o(T^{d+2})$。第二项本身用可积尾趋零即得 $o(T^{d+2})$，故结论成立。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

频率小于 $\omega$ 的计数是 $(2\pi)^{-d}(\sigma_{d-1}/d)(\omega/c)^d$。对 $\omega$ 求导，$G=\sigma_{d-1}(2\pi)^{-d}c^{-d}$。独立分支可加，故两分支每单位体积的热容除以 $T^d$ 的极限是
$$
 \frac{\sigma_{d-1}}{(2\pi)^d}(c_1^{-d}+c_2^{-d})
        \Gamma(d+2)\zeta(d+1).
$$
不需要把两种速度先作平均。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

在整个区间 $\omega\ge\omega_0$ 上，$\mathcal C(\omega/T)=(\omega/T)^2\exp(-\omega/T)(1+o(1))$，相对误差对 $\omega$ 一致趋零。令 $\omega=\omega_0+Ty$，积分热容等价于
$$
 G T^{-1}\exp(-\omega_0/T)
   \int_0^{(\omega_1-\omega_0)/T}(\omega_0+Ty)^2\exp(-y)\,dy.
$$
将积分域外补零，因 $T$ 小且区间内 $\omega\le\omega_1$，被积函数由 $\omega_1^2\exp(-y)$ 支配，逐点趋于 $\omega_0^2\exp(-y)$，故积分趋 $\omega_0^2$。单个频率最低的离散模态前因子为 $\omega_0^2T^{-2}$，连续密度多积分了一个宽度约 $T$ 的频率区间，前因子相应少一阶逆温度。

</div>

## 第40章　有限晶格在降温时先看见能隙，还是先看见 Debye 幂律

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$L=2$ 时索引代表取 $\{-1,0\}$；每个非零分量贡献 $\sin^2(\pi/2)=1$。最低频率是 $2c$，且恰一个非零坐标的选择数为 $d$，因为正负索引在模二中相同。$d=1$ 时去掉零后只剩一项，总热容恰为 $\mathcal C(2c/T)$。此时 (40.3) 需要把重数 $2d$ 改成 $d$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

每点热容的高温极限是 $(L^d-1)/L^d$。由 (39.3)，
$$
 c_L(T)=1-L^{-d}-\frac1{12L^d T^2}\sum_n\omega_L(n)^2+O(T^{-4}),
$$
零索引加入平方和无影响。因为 $L^{-1}\sum_{n\in I_L}\sin^2(\pi n/L)=1/2$（用 $\cos(2\pi n/L)$ 的根单位和为零），$\sum_n\omega_L(n)^2/L^d=2dc^2$，二阶修正即 $-dc^2/(6T^2)$。固定 $L$ 时余项的估计来自有限多模态的 Taylor 公式。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

$d=1$ 时 $\sigma_0=2$，$\Gamma(3)\zeta(2)=\pi^2/3$，(40.5) 给系数 $\pi/(3c)$。故先取 $L\to\infty$ 后取 $T\downarrow0$ 的归一化极限为 $\pi/(3c)$；由 (40.3)，固定有限 $L$ 的 $T^{-1}c_L(T)$ 趋于零，再取 $L\to\infty$ 仍是零。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

把 (40.1) 的分母分别改为 $L_i$，索引取 $\prod I_{L_i}$。固定 $n\ne0$ 时，$L\sin(\pi n_i/L_i)\to\pi n_i/\alpha_i$，故各项热容趋于所写的项。对于域内的索引，由正弦弦下界及 $L_i\le\alpha_i L$，频率除以 $T_L$ 至少为
$4\sqrt{\sum_i n_i^2/\alpha_i^2}/\tau\ge4|n|/(\tau\max_i\alpha_i)$。
利用 $\mathcal C$ 单调和指数衰减，在 $\mathbb Z^d$ 上有可和的统一支配。域外补零后由支配收敛得到结论。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

任意固定紧区间 $[\tau_0,\tau_1]\subset(0,\infty)$ 上，每项关于 $\tau$ 连续且由 $\mathcal C(2\pi|n|/\tau_1)$ 支配，该和式有限，故一致收敛给连续性。因 $\mathcal C$ 严格递减，非零索引的每一项随 $\tau$ 严格增加；正项和的差至少是某一项的严格正差，故 $F_d$ 严格递增。由 (40.7)，$F_2(\tau)/\tau^2$ 在 $\tau\downarrow0$ 时趋零；$\tau\to\infty$ 时趋
$\sigma_1(2\pi)^{-2}\Gamma(4)\zeta(3)=3\zeta(3)/\pi$（$\sigma_1=2\pi$）。

</div>

## 第41章　把两个温度的平衡态放在一起，能否用熵给它们之间的差异定量

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

新配分函数 $\tilde Z=e^{-\beta c}Z$，分子分母同时乘 $e^{-\beta c}$，故概率不变。新平均能量 $\tilde U=U+c$，中心化能量 $\tilde E_i-\tilde U=E_i-U$，故方差不变。相对熵由概率确定不变，而长度由方差给出也不变。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

令新反温度 $s$，新概率 $\tilde p_s(i)=e^{-saE_i}/\sum e^{-saE_j}=p_{as}(i)$。对应方差 $\tilde V(s)=a^2 V(as)$，换元 $\beta=as$ 后 $\int_{\beta_0/a}^{\beta_1/a}\sqrt{\tilde V(s)}ds=\int_{\beta_0}^{\beta_1}\sqrt{V(\beta)}d\beta$。这是能量单位或整体能级缩放时相应改反温度后的不变性。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

所有权重正且能量不全相等，所以 $V>0$ 在整个有限区间成立；连续性与紧性给 $v_-=\min V>0$、$v_+=\max V<\infty$。用 (41.4) 在积分内以下、上界代替 $V$，并用 $\int_0^1(1-s)ds=1/2$，即得两界。两端点的前后顺序不影响此界，因为 (41.4) 已含步长平方。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

$g_0=g_1=1$ 时 $\beta=0$ 有 $r=1/2$，$\beta\to+\infty$ 有 $r\to0$，由 (41.11) 长度为 $2\arcsin(1/\sqrt2)=\pi/2$。$\beta\to-\infty$ 时 $r\to1$，故从负端至正端的总长为 $2(\arcsin1-\arcsin0)=\pi$，是球面上四分之一大圆弧长的两倍。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

$p_0=(1/2,1/2)$，$p_\alpha=(3/4,1/4)$。故 $D(p_0\mid p_\alpha)=\frac12\log(2/3)+\frac12\log2=\frac12\log(4/3)$；$D(p_\alpha\mid p_0)=\frac34\log(3/2)+\frac14\log(1/2)=\frac34\log3-\log2$。两式之和为 $\frac14\log3$。右侧 $(\alpha-0)(U(0)-U(\alpha))=(\log3/\Delta)(\Delta/2-\Delta/4)=\frac14\log3$，相符。

</div>

## 第42章　把温度分成很多小步，每一步怎样安排才使总熵增加最少

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

能量不全相同给 $U'(\beta)=-V(\beta)<0$。$\alpha>\beta$ 时 $U(\alpha)<U(\beta)$，系统向较冷热库放出正热量 $U(\beta)-U(\alpha)$。由 (41.4)，$D(p_\beta\mid p_\alpha)=(\alpha-\beta)^2\int_0^1(1-s)V(\beta+s(\alpha-\beta))ds>0$，由 (42.2) 即总熵严格正。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

取 $\beta_A<t<\beta_B$。原熵 $D(p_{\beta_A}\mid p_{\beta_B})$，新熵是 $D(p_{\beta_A}\mid p_t)+D(p_t\mid p_{\beta_B})$。用 (41.3) 相减，$\psi$ 项全部相消，结果 $(\beta_B-t)(U(\beta_A)-U(t))>0$。因 $V>0$ 使 $U$ 严格递减，故拆分后严格降低总熵。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

若 $V\equiv v>0$，由 (41.4) 每步熵严格等于 $v h_j^2/2$。又 $h_j\ge0,\sum h_j=\beta_B-\beta_A$，Cauchy 给 $\sum h_j^2\ge(\beta_B-\beta_A)^2/N$，仅等间距达到。因此精确最小值为 $v(\beta_B-\beta_A)^2/(2N)=L^2/(2N)$。这里把 $V$ 当成恒定的数学度量即可，不需要强行用有限非平凡能级实现它。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

等简并两能级的 $r(\beta)=1/(1+e^{\beta\Delta})$，在 $\beta>0$ 时 $0<r<1/2$ 且 $r'=-\Delta r(1-r)<0$。$V'=\Delta^2(1-2r)r'<0$。由 (42.8)，最优分区下一步反温度间隔严格大于上一步，因为左积分严格大于 $V(t_j)(t_j-t_{j-1})$。等反温度分步的系数是 (42.9) 左侧；$V$ 严格递减非恒定，Cauchy 严格不等式使该系数大于等热力学长度分步的 $L^2/2$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

等长度分区每段 $d_j=L/N$，但 $d_j=\int_{t_{j-1}}^{t_j}\sqrt V\,ds\ge\sqrt{v_-}h_j$，故 $h_j\le L/(N\sqrt{v_-})$。由 (42.7)，单步误差至多 $C h_j d_j^2$，求和不超过 $C[L/(N\sqrt{v_-})]\cdot N(L/N)^2=C L^3/(\sqrt{v_-}N^2)$，即 $O(N^{-2})$。

</div>


## 第43章　等热力学长度方案的下一阶误差，为什么只在两端留下一个对数比

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

由 $V=g^2,V'=2gg'$，有 $D=g^2h^2/2+(gg'/3)h^3+O(h^4)$；而 $d^2/2=g^2h^2/2+(gg'/2)h^3+O(h^4)$。相减得到 $D-d^2/2=-(gg'/6)h^3+O(h^4)$。因 $h^3=d^3/g^3+O(d^4)$，系数为 $-g'/(6g^2)=-V'/(12V^{3/2})$。在坐标 $u=\ell(\beta)$ 下 $du/d\beta=\sqrt V$，所以 $\frac d{du}\log V(\ell^{-1}(u))=V'/V^{3/2}$，如题所示。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

这里 $K=2,B-A=2$，由 (43.2) 有 $|\log(h_{j+1}/h_j)|\le2h_j$。任意两项沿相邻步相乘得到 $|\log(h_i/h_j)|\le2\sum h_j=4$，故任意两步之比都在 $[e^{-4},e^4]$。平均步长为 $2/N$，由最大最小步长比界得每一步
$$
  \frac{2e^{-4}}{N}\le h_j\le\frac{2e^4}{N}.
$$

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

记 $l=L/N$，直接展开 $\sum_j(l+\epsilon_j)^2=Nl^2+2l\sum_j\epsilon_j+\sum_j\epsilon_j^2=L^2/N+\sum_j\epsilon_j^2$。后项介于 $0,C^2/N^3$。另外
$$
 |d_j^3-l^2d_j|=|d_j||\epsilon_j||d_j+l|\le
 |d_j|\frac{C}{N^2}\left(\frac{2L}{N}+\frac C{N^2}\right).
$$
对长度步长有 $d_j\ge0$ 且 $\sum_jd_j=L$，故和不超过 $2CL^2/N^3+C^2L/N^4$，为 $O(N^{-3})$。若只按题中的代数条件，不预先使用 $d_j>0$，也可由 $\sum|d_j|\le L+C/N$ 得同样阶。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

高能态概率为 $z(\beta)=1/(1+e^\beta)$，所以 $V=z(1-z)=e^\beta/(1+e^\beta)^2$。对 $\beta>0$，$z<1/2$ 且 $z'=-z(1-z)<0$，因此 $V'=(1-2z)z'<0$。所以 $V(B)<V(A)$，$\log(V(B)/V(A))<0$，(43.7) 的二阶修正为正（在领先项之上）。反向热化交换两个端点，长度仍相同、对数比反号，二阶修正为负。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

若 $V(A)=V(B)>0$，对数修正为零，故 $m_N=L^2/(2N)+O(N^{-3})$，等长度分区具有同样的渐近式。命题43.3还给最优分区的每个 $d_j=L/N+O(N^{-2})$，相邻步差 $O(N^{-3})$。端点相等只是一个边界条件，不能使整个区间的 $V$ 必为常数；内部变化仍会进入更高阶项和驻点条件。所证是误差阶而非有限 $N$ 的严格等长度最优性。

</div>

## 第44章　两个 Gibbs 平衡态之间的长度，在所有概率分布中是否已经最短

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

根向量分别为 $(2,1)/\sqrt5,(1,2)/\sqrt5$，其内积为 $4/5$，所以 Fisher 距离为 $2\arccos(4/5)$。在 $t=1/2$，(44.4) 两系数相同，根向量正比于 $(3,3)$；单位长度确定其为 $(1,1)/\sqrt2$，故中点概率为 $(1/2,1/2)$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

因 $Z'/Z=-\sum_i E_i p_\beta(i)=-U(\beta)$，对 $p_\beta(i)=e^{-\beta E_i}/Z$ 求导给 $\partial_\beta p_\beta(i)=(-E_i+U)p_\beta(i)$。代入 Fisher 线元平方并化简得到 $\sum_i(E_i-U)^2p_\beta(i)=V(\beta)$。又
$$
 \sum_i\sqrt{p_A(i)p_B(i)}
 =\frac{\sum_i e^{-(A+B)E_i/2}}{\sqrt{Z(A)Z(B)}}
 =\frac{Z((A+B)/2)}{\sqrt{Z(A)Z(B)}}.
$$

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

高能级总概率 $z(\beta)=3e^{-2\beta}/(1+3e^{-2\beta})$。在 $A$ 时 $e^{-2A}=1/3$，故 $z(A)=1/2$；在 $B$ 时 $e^{-2B}=1/9$，故 $z(B)=1/4$。由 (44.8)，$L=2(\arcsin(1/\sqrt2)-\arcsin(1/2))=2(\pi/4-\pi/6)=\pi/6$。这也等于所有严格正概率路径的最短 Fisher 长度。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

若有非零系数 $c_0,c_1,c_2$ 使对整段温度 $c_0u_0+c_1u_1+c_2u_2=0$，乘 $\sqrt{Z(\beta)}$ 得 $c_0+c_1e^{-\beta/2}+c_2e^{-\beta}=0$。令 $y=e^{-\beta/2}$，则二次多项式 $c_0+c_1y+c_2y^2$ 在非退化区间 $[e^{-B/2},e^{-A/2}]$ 恒为零，所有系数必为零，矛盾。于是 Gibbs 轨迹不在一个过球心的二维平面，不能是短大圆弧，由定理44.1 的等号刻画，(44.7) 必严格不等。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

令总高能态概率为 $z$，四微观态概率为 $((1-z)/2,(1-z)/2,z/2,z/2)$。根向量恰写成 $\sqrt{1-z}\,u_0+\sqrt z\,u_1$，其中 $u_0=(1,1,0,0)/\sqrt2,u_1=(0,0,1,1)/\sqrt2$ 正交归一。故两端内积与二维分组向量 $(\sqrt{1-z},\sqrt z)$ 的内积相同；路径导数在这组正交基中的欧氏长度也相同，由 (44.2) Fisher 长度保持。等号判据数的是不同能值，即有效根坐标空间中指数函数的不同指数数目，而不是概率向量的总坐标数。

</div>


## 第四十五章习题解答

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

对 $M_j=\sum_i p_i X_i^j$ 求导，由 $p_i'=-X_ip_i$、$X_i'=V$ 得
$$
 M_j'=-\sum_i p_i X_i^{j+1}+jV\sum_i p_iX_i^{j-1}
      =-M_{j+1}+jVM_{j-1}.
$$
其中 $M_0=1$、$M_1=0$。取 $j=1$ 给 $M_1'=-V+V=0$，取 $j=2$ 得 $V'=-M_3$，取 $j=3$ 得 $M_3'=-M_4+3V^2$。又 $U'=\sum_i E_i p_i'=-\mathbb E(E X)=-V$，所以 $X_i'=-U'=V$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

在 $L^2$ 内积下 $1,Y$ 是一组正交归一的向量；$Y^2$ 的系数分别是 $\langle Y^2,1\rangle=1$ 与 $\langle Y^2,Y\rangle=\mathbb EY^3$。投影的平方范数为 $1+(\mathbb EY^3)^2$，不超过 $\|Y^2\|_2^2=\mathbb EY^4$。等号当且仅当 $Y^2=1+(\mathbb EY^3)Y$ 几乎必然，因此 $Y$ 的概率法集中在该非零二次多项式的至多两个实根上。方差一进一步排除单个点，于是恰两点。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

均匀态对称，故 $U=M_3=0$。平方的平均为 $(4+1+1+4)/4=5/2$，四次幂平均为 $(16+1+1+16)/4=17/2$，所以
$$
 \kappa_g^2=\frac{17/2}{(5/2)^2}-1=\frac9{25}.
$$
若 $E$ 改为 $aE+b$（$a\ne0$），均匀态仍均匀、中心变量变为 $aX$，$V$ 乘 $a^2$、$M_3$ 乘 $a^3$、$M_4$ 乘 $a^4$。式 (45.4) 中每个比率均不变。因此对应均匀态的测地曲率不变。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

直接求导 $u_s=(-\sin(s/r),\cos(s/r),0)$，长度一；$u_{ss}=(-\cos(s/r)/r,-\sin(s/r)/r,0)$，故 $|u_{ss}|^2=1/r^2$。又 $u\cdot u_{ss}=-1$，所以 $\kappa_g^2=1/r^2-1=c^2/r^2$。对小正 $t$，欧氏弦长为 $2r\sin(t/(2r))=t-t^3/(24r^2)+O(t^5)$。球面距离由 $2\arcsin(\text{弦长}/2)$ 给出，故
$$
 d_{\mathbb S}=t-\frac{(1/r^2-1)t^3}{24}+O(t^5),
$$
恰与 (45.5) 的三次项一致。该例可不在正象限；引理45.3 本来适用于一般单位球面小弧。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

单位球面的弧长记为 $t$，端点夹角为 $d_{\mathbb S}$。Fisher 路径长度是 $\mathcal L=2t$，端点距离 $d_F=2d_{\mathbb S}$，故
$$
 \mathcal L-d_F=2(t-d_{\mathbb S})
 =2(\kappa_g^2t^3/24+O(t^4))
 =\kappa_g^2\mathcal L^3/96+O(\mathcal L^4).
$$
曲率仍按单位球面定义，长度乘二后，一个三次项的系数要乘 $2/2^3=1/4$；因此不能保留 $1/24$。

</div>

## 第四十六章习题解答

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

记端点根坐标第 $i$ 个分量的最小值为 $m_i=\min(\sqrt{p_i},\sqrt{q_i})$。对 $0<t<1$，两个插值系数都是正的，且其和
$$
 \frac{\sin((1-t)\theta)+\sin(t\theta)}{\sin\theta}\ge1
$$
来自正弦在 $[0,\theta]$ 上的凹性。因此 $u_i(t)\ge m_i$，平方给 $p_i(t)\ge\min(p_i,q_i)$。端点显然满足，且 $p=q$ 时用常值路径即可。于是端点属于 $\mathcal P_\varepsilon$ 已保证短弧全部属于它。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

令 $\Delta_i=hp_i'+h^2p_i''/2+O(h^3)$。相对熵的对数展开中线性项为零，二次项给 $h^2\sum p_i'^2/(2p_i)=h^2/2$，三次项给
$$
 \frac12\sum_i\frac{p_i'p_i''}{p_i}
     -\frac13\sum_i\frac{p_i'^3}{p_i^2}.
$$
由单位速度约束求导得 $\sum p_i'p_i''/p_i=(1/2)\sum p_i'^3/p_i^2$，故三次系数为 $-\sum_i p_i'^3/(12p_i^2)$。交换端点是把同一路径弧长方向取反，起点移到 $s+h$，导数变号，三次系数成为 $-k(s+h)=-k(s)+O(h)$；乘 $h^3$ 后仍只有四阶差别。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

两个根向量为 $(\sqrt3/2,1/2)$ 与 $(1/\sqrt2,1/\sqrt2)$，其角度分别为 $\pi/6,\pi/4$，所以球面夹角 $\theta=\pi/12$、$d_F=\pi/6$。两根向量张成 $\mathbb R^2$，正交投影的两个对角元均为一。由 (46.7)，$N^{-2}$ 项系数为
$$
 -\frac{(\pi/6)^2}{12}
 \left[\log\frac{1/2}{3/4}+\log\frac{1/2}{1/4}\right]
 =-\frac{\pi^2}{432}\log(4/3).
$$
该负号只修正领先的正成本，并不表示总相对熵为负。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

每步 $h=d/N$。由命题46.3，两方向的局部系数分别为 $k(s)$ 和 $-k(s)$，取平均后为 $h^2/2+O(h^4)$，三次项完全抵消。求和得
$$
 \sum_j \tfrac12\big[D(p_{j-1}\mid p_j)+D(p_j\mid p_{j-1})\big]
 =\frac{d^2}{2N}+O(N^{-3}),
$$
所以没有 $N^{-2}$ 项。若端点相同，常值方案的对称代价恒零。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

在两能级系统，将每个简并组汇总，端点组概率分别写成 $(1-z_A,z_A)$、$(1-z_B,z_B)$，$z_\beta$ 是高能组概率。第四十四章证明组内相对分布始终均匀，且两能级 Gibbs 根曲线沿短大圆弧而不折返，因此 $d=L$，等 Fisher 长度和等热力学长度的分区完全相同。相对熵也因组内条件分布相同而等于组概率的相对熵。对两个分组，投影对角元均为一，所以 (46.7) 中对数和为
$$
 \log\frac{1-z_B}{1-z_A}+\log\frac{z_B}{z_A}
 =\log\frac{z_B(1-z_B)}{z_A(1-z_A)}
 =\log\frac{V(B)}{V(A)},
$$
末式利用 $V(\beta)=\Delta^2 z_\beta(1-z_\beta)$。故二阶系数恰与 (43.7) 的等长度可行方案相同。

</div>


## 第四十七章习题解答

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

用 $0\log0=0$ 代入 (47.4)，$j(x,0)=x\log2/2$（$x=0$ 时延拓为零）。若支持不交，逐分量一侧为零，所以 $J(p,q)=(\sum_i p_i+\sum_i q_i)\log2/2=\log2$；同时 $h^2=\sum_i(p_i+q_i)=2$。故 $J=(\log2)h^2/2$，达到下界。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

由 (47.5)，
$$
 \|\Psi(p)\|^2=\sum_i j(p_i,0)=\frac{\log2}{2}\sum_i p_i
                                =\frac{\log2}{2}.
$$
所以展开平方距离 (47.7) 得 $J(p,q)=\log2-2\langle\Psi(p),\Psi(q)\rangle_{\mathcal H}$。嵌入像位于固定半径的 Hilbert 球面内，这并不表示像本身是整张球面。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

$J(p,r)=\log2$。而 $p,q$ 的平均态为 $(3/4,1/4)$，熵 $\log4-(3/4)\log3$；于是 $J(p,q)=\frac32\log2-\frac34\log3=J(q,r)$。两差之和为 $3\log2-\frac32\log3<\log2$，因为 $4<3^{3/2}$（平方即 $16<27$）。所以 $J(p,r)>J(p,q)+J(q,r)$，只有平方根满足度量的三角不等式。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

$\delta=(\epsilon,-\epsilon)$，故 $J=\epsilon^2(1/u+1/(1-u))/8+O(\epsilon^3)=\epsilon^2/[8u(1-u)]+O(\epsilon^3)$。平方根的 Taylor 展开给
$$
 h^2=\frac{\epsilon^2}{4}\left(\frac1u+\frac1{1-u}\right)+O(\epsilon^3).
$$
因 $u\in(0,1)$，二次系数正，故 $J/h^2\to1/2$。因此任何更小的统一上界常数在两态充分接近时都会失败。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

代入 (47.8)，对角项皆零，得到
$$
 -4J(p_1,p_2)+2J(p_1,p_3)-4J(p_2,p_3)\le0,
$$
即 $J(p_1,p_3)\le2[J(p_1,p_2)+J(p_2,p_3)]$。等号恰当 $\Psi(p_1)-2\Psi(p_2)+\Psi(p_3)=0$，即 Hilbert 嵌入的第二态是另两态的精确中点。因三嵌入向量均处于同一半径球面上（练习47.2），中点保持同一半径只有两端向量相同时成立，进而三态全相同。否则为严格不等式。

</div>

## 第四十八章习题解答

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

支持不交，由 (48.3) 得 $\mathcal J_\pi=S(\pi)=-\theta\log\theta-(1-\theta)\log(1-\theta)$，其一阶导数为 $\log((1-\theta)/\theta)$，二阶导数为 $-1/\theta-1/(1-\theta)<0$。故唯一最大值在 $\theta=1/2$ 取 $\log2$。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

混合分布 $\bar p=(2/3,1/3)$，三个来源各自身熵为零，故整体混合熵为 $-\frac23\log(2/3)-\frac13\log(1/3)$。合并前两标签所得两个组权重为 $2/3,1/3$，组分布仍是两个互不重叠点质量，所以组间熵正是整体值。两组内各自所有来源分布均相同（第二组只有一个来源），组内混合熵都是零，与 (48.5) 相符。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

观察矩阵为 $\begin{pmatrix}1-\epsilon&\epsilon\\\epsilon&1-\epsilon\end{pmatrix}$，两个观察边际分别是两行，平均为 $(1/2,1/2)$。故观察后混合熵
$$
 \log2+\epsilon\log\epsilon+(1-\epsilon)\log(1-\epsilon)
       =\log2-S((\epsilon,1-\epsilon)).
$$
原始混合熵为 $\log2$，损失是二元熵 $S((\epsilon,1-\epsilon))$。在 $\epsilon=0$ 时无损，在 $\epsilon=1/2$ 时观察与标签无关，混合熵降为零。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

混合概率为 $\bar p=(3/8,3/8,1/4)$。由 (48.2)，前两个状态各自的标签后验均为 $(2/3,1/3)$，第三态后验为 $(0,1)$（第一个来源不出现）。把前两种状态合并，观察后验仍为 $(2/3,1/3)$，且第三状态保留。按等号判据无损。若合并第二、第三状态，两个状态的后验不同且其原混合概率皆正，合并后验不可能同时等于二者，所以 (48.6) 严格正，确实损失来源信息。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

全部支持不交，$\mathcal J_\pi=S(\pi)=\log L$。不同来源两两的 $J$ 均为 $\log2$，相同来源为零；因此 $M_\pi=(1-1/L)\log2$。当 $L\ge2$，这个量最多小于 $\log2$，而 $\log L\ge\log2$，故 $M_\pi<\mathcal J_\pi$，说明平方根散度的两两几何平均并不能替代整体来源标签混合熵。

</div>


## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

相对熵为 $(3/4)\log(3/2)+(1/4)\log(1/2)$。Pearson 散度为 $[(1/4)^2+(-1/4)^2]/(1/2)=1/4$。Hellinger 平方距离由 $\sum_ip_i+\sum_iq_i-2\sum_i\sqrt{p_iq_i}$ 得
$$
 2-2\left(\sqrt{3/8}+\sqrt{1/8}\right)
 =2-\frac{\sqrt3+1}{\sqrt2}.
$$
三者非负，由引理49.1可直接解释。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

四个输入比值为 $(8/5,8/5,2/5,2/5)$。第一种分组每组内比值相同，输出概率分别为 $P=(4/5,1/5),Q=(1/2,1/2)$，由定理49.2任意严格凸散度保持原值。第二种分组每组内比值不同，输出 $P=Q=(1/2,1/2)$，故散度为零，严格小于原输入的正散度。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

第一种分组时按 $q$ 的组内条件分布构造
$$
 R=\begin{pmatrix}1/2&1/2&0&0\\0&0&1/2&1/2\end{pmatrix}.
$$
则 $(4/5,1/5)R=(2/5,2/5,1/10,1/10)=p$，而 $(1/2,1/2)R=(1/4,1/4,1/4,1/4)=q$。第二种输出两分布完全相同，任一固定矩阵乘上这两相同的概率结果也必相同，不可能同时恢复两个不同的输入概率。故不存在共同恢复核。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

$v_i=\log(p_i/q_i)$ 给 $\sum_iq_i e^{v_i}=\sum_ip_i=1$，所以 (49.5) 中证书值正为 $\sum_i p_i\log(p_i/q_i)$，达到等号。若 $v$ 加公共常数 $c$，第一项增加 $c\sum_i p_i=c$，第二项中的归一化和乘 $e^c$、取对数也增加 $c$，二者恰好相消，证书不变。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

令 $D(\varepsilon)=(1/2+\varepsilon)\log(1+2\varepsilon)+(1/2-\varepsilon)\log(1-2\varepsilon)$。则 $D(0)=D'(0)=0$，且
$$
 D''(\varepsilon)=\frac1{1/2+\varepsilon}+\frac1{1/2-\varepsilon}
                =\frac4{1-4\varepsilon^2}.
$$
因此 $D(\varepsilon)=2\varepsilon^2+o(\varepsilon^2)$，而全变差为 $|\varepsilon|$。比值趋二，恰逼近 (49.6) 的常数。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

$w=(3/4-t/2,\ 1/4-t/2)$。$t=1/2$ 时 $w=(1/2,0)$，负质量零；$t=1$ 时 $w=(1/4,-1/4)$，两侧质量均为 $1/4$；$t=3/2$ 时 $w=(0,-1/2)$，正质量零；$t=2$ 时两分量均负，正质量仍零。因此利用 (50.4)，这四个折线散度分别为 $0,1/4,0,0$，与直接代 (50.3) 一致。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

两行的差为 $(1-2\varepsilon,-1+2\varepsilon)$，故 $\eta=|1-2\varepsilon|$。原 Pearson 散度为 $h^2/(1/2)+h^2/(1/2)=4h^2$，输出仍以均匀概率为参考，其偏移为 $(1-2\varepsilon)h$，故新散度为 $4(1-2\varepsilon)^2h^2$。因原散度正，比例为 $\eta^2$；当 $0<\eta<1$ 时严格小于统一上界 $\eta$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

两不同输入行只在共享标签重叠，重叠质量为 $3/10$，所以 $\eta=7/10$。由 (50.11)，相对熵精确乘 $7/10$。两个不同输入点质量的输出都以 $3/10$ 落在公共标签，但另有各自互不重叠的标签质量 $7/10$，因此输出全变差为 $7/10$，与输入全变差一的比例正确核对系数。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

第一、二行差为 $(1/2,0,-1/2)$，全变差 $1/2$；第一、三行差 $(1/4,1/4,-1/2)$，全变差 $1/2$；第二、三行差 $(-1/4,1/4,0)$，全变差 $1/4$。所以 $\eta(K)=1/2$。由 (50.9) 归纳得 $\eta(K^m)\le2^{-m}$ 对所有正整数 $m$ 成立。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

编号 $0,\ldots,5$，相距三个边的顶点（例如零和三）的单步支撑分别是 $\{5,0,1\}$ 与 $\{2,3,4\}$，互不重叠，故 $\eta(K)=1$。任意两顶点最短环距离不超过三，沿最短路走，再用原地步补足三步；每一指定步的概率至少 $1/4$，故存在概率不小于 $(1/4)^3=1/64$ 的路径，得到全部三步矩阵项至少为 $1/64$。任意两行的重叠质量至少为 $6/64=3/32$，故 $\eta(K^3)\le29/32$。均匀分布 $q$ 平稳，由 (50.10) 对 $K^3$ 幂迭代得 $D_{\rm KL}(pK^{3m}\Vert q)\le(29/32)^mD_{\rm KL}(p\Vert q)$；额外的一或两步再由数据处理保证不增加。这里取严格正输入 $p$，与定理50.4的假设一致。

</div>


## 第五十一章习题解答

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

矩约束直接给第二状态概率 $3/4$、第一状态概率 $1/4$，所以最优分布就是这一唯一可行分布。指数公式给 $p_2/p_1=e^\theta$，故 $\theta=\log3$。最小相对熵为

$$
 \frac14\log(1/2)+\frac34\log(3/2)
             =\frac34\log3-\log2 .
$$

目标矩严格介于零和一，故全支撑内部结论适用。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

均匀参考分布 $q=(1/3,1/3,1/3)$ 的矩为 $(-1+0+1)/3=0$，所以它自身可行且 $D(q\|q)=0$，非负性及等号条件给唯一最优者。由指数公式 $\theta=0$ 即实现该参考分布，(51.4) 给 Hessian 为均匀分布下的方差 $\operatorname{Var}(A)=((-1)^2+0^2+1^2)/3-0^2=2/3$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

此处 $W=\operatorname{span}\{(1,0)\}$，第二坐标方向为 $W^\perp$。增加任意第二参数将每个 $e^{\theta\cdot A_i}$ 同乘相同常数，此常数在归一化中消去，所以第二分量不可识别。参考均匀时矩为 $(1,1)$，就是目标，故最优分布仍均匀。规范参数限制在 $W$ 后可取且只能取 $(0,0)$，由该方向严格凸性或相邻概率比均应为一得到唯一性。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

该分布的矩为 $(-1)/2+1/2=0$，确实可行。上一题的最优分布 $p^*=q$，所以 (51.5) 的右侧为 $D(p\|q)+0$，恒等式成立。直接计算 $D(p\|q)=\tfrac12\log(3/2)+0+\tfrac12\log(3/2)=\log(3/2)$。零坐标贡献按定义为零。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

目标矩二是状态值最大值。若在状态零或一上有正概率，矩严格小于二，故唯一可行分布为 $(0,0,1)$。相对熵为 $\log(1/(1/3))=\log3$。任意有限指数参数都使前两状态概率严格正，因此不可能实现该矩。目标在凸包相对边界，而非内部，这与第51.5节一致。

</div>

## 第五十二章习题解答

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

由 (52.1) 两行分别乘 $(1/2)/(1/4)=2$、$(1/2)/(3/4)=2/3$。根据 (52.4)，

$$
 D(R_aX\|X)=\frac12\log2+\frac12\log(2/3)
                         =\frac12\log(4/3).
$$

无需知道每行内部元素，因为同一行使用统一缩放，代价只依赖当前及目标行边缘。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

第二步行和为 $(17/35,18/35)$，故第三步两个行因子分别为 $35/34,35/36$。计算

$$
 P^{(3)}=
 \begin{pmatrix}
  (35/34)(2/7)&(35/34)(1/5)\\
  (35/36)(3/14)&(35/36)(3/10)
 \end{pmatrix}
 =
 \begin{pmatrix}5/17&7/34\\5/24&7/24\end{pmatrix}.
$$

第一行和 $10/34+7/34=1/2$，第二行和 $12/24=1/2$，行边缘重新精确。列边缘此时一般还需继续调整。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

设行因子为 $u_1,u_2$，行缩放后交叉比的分子、分母都乘 $u_1u_2$，所以不变；同理列缩放使它们都乘两个列因子的积，仍不变。由收敛定理，交叉比在严格正极限处连续，保持原值。双均匀边缘的表形如 $\bigl(\begin{smallmatrix}z&1/2-z\\1/2-z&z\end{smallmatrix}\bigr)$，交叉比为 $(z/(1/2-z))^2$，等于一且 $z,1/2-z>0$，故 $z=1/4$。极限四个元素都为 $1/4$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

独立表 $Q_{ij}=q_i r_j$ 的行和为 $q_i$，所以行缩放得到 $(R_aQ)_{ij}=a_i r_j$。该表列和为 $r_j$，再乘列因子 $b_j/r_j$，得到 $P_{ij}=a_i b_j$。它同时满足两个指定边缘且具有 $Q_{ij}(a_i/q_i)(b_j/r_j)$ 的正缩放形式，由 (52.7) 即为唯一双边缘最优表。后续投影不再改变它。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

由 (52.11)，逐步有 $\|P^{(k+1)}-P^{(k)}\|_1^2\le4D(P^{(k+1)}\|P^{(k)})$。对全部步骤求和并用 (52.10)，得所需上界。平方差可和只蕴含相邻差趋零，不保证差范数本身绝对可和；一般序列可能缓慢漂移或振荡。例如单位圆上的序列 $z_k=e^{i\log(k+1)}$ 满足 $|z_{k+1}-z_k|\le\log(k+2)-\log(k+1)\le1/(k+1)$，故平方差和有限，而 $\log(k+1)$ 无界且相邻差趋零，使相位依次接近整数倍 $2\pi$ 及奇数倍 $\pi$，所以存在两个不同聚点 $1,-1$，序列不收敛。定理52.3 还使用严格正性、紧性和唯一最优聚点才能证明整个概率表序列收敛。

</div>
