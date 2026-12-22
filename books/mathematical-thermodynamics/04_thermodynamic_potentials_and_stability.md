# 第四章　改变控制变量：自由能、焓与热容差

内能的自然坐标是熵与体积。但实验里，温度计和热浴能直接给出温度，活塞外的砝码能给出压强，熵却不容易直接设定。换成温度、压强作坐标时，不能只把内能公式中的字母换掉：沿用内能，它的微分仍要经过 $T\,dS-p\,dV$，新的控制变量没有成为微分中独立的两项。减掉或加上恰当的共轭乘积，才能让所控制的量直接出现在微分里。

## 4.1 何时可以用温度和压强作坐标

**定义 4.1（严格稳定的光滑状态模型）。** 在非空开矩形 $D=I_S\times I_V\subset\mathbb R\times(0,\infty)$ 上，给定 $U\in C^2(D)$。按[第二章](02_exactness_and_maxwell_relations.md)命题 2.7，定义 $T=U_S$、$p=-U_V$。要求 $T>0$，并且在 $D$ 的每一点，
$$
a=U_{SS}>0,\qquad b=U_{SV},\qquad c=U_{VV},\qquad D_U=ac-b^2>0.
$$
这些条件称为本章的严格微分稳定性，即 Hessian 正定：二次型可写为 $a(u+bv/a)^2+(D_U/a)v^2$。特别地 $c>0$。条件只描述这一片均匀平衡态的局部曲率；不把它当作任意材料、相界或零温点处的默认假设。

在固定 $V$ 时，若要让 $U-TS$ 对 $S$ 在某个内部状态处取极小，驻点条件正好是 $U_S=T$。同样，固定 $S$ 时，令 $U+pV$ 最小的内部体积满足 $U_V=-p$。因此压力项在这里是加号，而温度项是减号。

**定理 4.2（三种势及其自然变量）。** 在定义 4.1 的条件下，考虑下列三种控制变量，并只在由 $D$ 中状态实际达到的控制值上定义变换：
$$
\begin{aligned}
F(T,V)&=\min_{s\in I_S}\big(U(s,V)-Ts\big),\\
H(S,p)&=\min_{v\in I_V}\big(U(S,v)+pv\big),\\
G(T,p)&=\min_{(s,v)\in D}\big(U(s,v)-Ts+pv\big).
\end{aligned}
$$
三者分别称为 Helmholtz 自由能、焓和 Gibbs 自由能。各最小点唯一，各控制变量的定义域是开集，各势都是 $C^2$，且
$$
dF=-S\,dT-p\,dV,\qquad
dH=T\,dS+V\,dp,\qquad
dG=-S\,dT+V\,dp .
$$
式中的其余状态量都在相应的唯一最小点上读取。

**证明。** 固定 $V$ 时，$U_S(s,V)$ 对 $s$ 严格递增，因为 $U_{SS}>0$。所以一旦给定的 $T$ 在该范围内，驻点存在且唯一；此点之前 $U(s,V)-Ts$ 的导数为负，此点之后为正，故它是全局最小点。固定 $S$ 时，以 $U_V$ 对 $v$ 的严格递增性和驻点条件 $U_V=-p$ 作同样推理，得到 $H$ 的唯一最小点。

对于双变量变换，给定一个满足 $(U_S,U_V)=(T,-p)$ 的状态 $x=(S,V)\in D$。对任意其他 $y\in D$，沿线段 $x+t(y-x)$ 考察 $U(s,v)-Ts+pv$，记所得一元函数为 $\varphi(t)$。由于 $D$ 是凸集，整条线段都在 $D$ 内。$\varphi'(0)=0$，而 $\varphi''(t)=(y-x)^{\mathsf T}(\nabla^2U)(x+t(y-x))(y-x)>0$，所以 $\varphi(1)>\varphi(0)$。故该驻点是唯一最小点，也不可能有两个不同状态给出同一个 $(T,p)$。

三个变换 $(S,V)\mapsto(T,V),(S,p),(T,p)$ 的 Jacobian 行列式分别为 $a,-c,-D_U$，都不为零。由逆函数定理，它们各自在每点附近有 $C^1$ 逆映射，像包含该点像的某个开邻域。由于已经证明每个控制值至多来自一个状态，局部逆在重叠处相同，故三个像开集上的逆映射都是 $C^1$。在最小点写出
$$
F=U-TS,\qquad H=U+pV,\qquad G=U-TS+pV.
$$
逐项求微分，用 $dU=T\,dS-p\,dV$，相消后就是定理公式。其右侧系数是相应逆映射的 $C^1$ 函数，故三势都为 $C^2$。

只要控制值落在上述像内，便不需另在无界状态空间上证明强制增长。反过来，若一个控制值没有对应状态，形式上仍可能算出有限下确界，但下确界不一定取到，不能据此宣称出现了一个新的平衡态。

## 4.2 两个热容的差究竟从哪里来

**定理 4.3（热容、膨胀与压缩的恒等式）。** 在定义 4.1 的任一状态处，定义
$$
\begin{aligned}
C_V&=T\left(\frac{\partial S}{\partial T}\right)_V,\qquad
C_p=T\left(\frac{\partial S}{\partial T}\right)_p,\\
\alpha&=\frac1V\left(\frac{\partial V}{\partial T}\right)_p,\qquad
\chi_T=-\frac1V\left(\frac{\partial V}{\partial p}\right)_T .
\end{aligned}
$$
前两项是可逆热的一形式在定容、定压支路上的单位升温系数；$\alpha$ 是等压体膨胀系数，$\chi_T$ 是等温压缩系数。则
$$
C_V=\frac{T}{a},\qquad C_p=\frac{Tc}{D_U},\qquad
\alpha=-\frac{b}{VD_U},\qquad \chi_T=\frac{a}{VD_U},
$$
所以
$$
C_p-C_V=\frac{Tb^2}{aD_U}
=\frac{TV\alpha^2}{\chi_T}\ge0.
$$
等号恰在 $\alpha=0$ 时成立。进一步，
$$
F_{TT}=-\frac1a,\qquad F_{TV}=\frac b a,\qquad F_{VV}=\frac{D_U}a.
$$
因此在这些状态，$F$ 对温度严格凹，对体积严格凸，这两种曲率不能混为同一个关于全部变量的凸性。

**证明。** 用 Hessian 的三个系数表示线性微分，
$$
dT=a\,dS+b\,dV,\qquad dp=-b\,dS-c\,dV .
$$
定容时直接得 $(\partial S/\partial T)_V=1/a$。以 $(T,p)$ 为坐标求解这个二元系统，得
$$
dS=\frac{c\,dT+b\,dp}{D_U},\qquad
dV=\frac{-b\,dT-a\,dp}{D_U}.
$$
取相应的系数，得到 $C_p,\alpha,\chi_T$。因 $T,V,a,D_U$ 均为正，所述差值等式可以直接通分得到，并且等号等价于 $b=0$ 或 $\alpha=0$。另一方面，以 $(T,V)$ 为坐标时 $dS=(dT-b\,dV)/a$。用定理 4.2 的 $F_T=-S$，得到前两条二阶偏导；再由 $F_V=-p$，
$$
d(-p)=b\,dS+c\,dV=\frac b a\,dT+\left(c-\frac{b^2}a\right)dV,
$$
即第三条。沿固定另一变量的任一连通区间，二阶导的符号给出相应凹凸性。

定压升温时，体积变化的方向不一定总为正。但无论膨胀还是收缩，热容差中出现的是 $\alpha^2$，不是 $\alpha$ 本身。这个平方来自解同一个耦合的二元线性系统，未另加材料定律。$\chi_T>0$ 则保证固定温度时增大压强对应体积变小。

**例题 4.4（理想气体的两套计算要对得上）。** 对[第三章](03_ideal_gas_entropy_and_reversible_paths.md)的常热容模型，用 $C,\kappa>0$，令参考值为 $E_0,S_0,T_0,V_0$。把熵公式反解为
$$
T(S,V)=T_0\exp\left(\frac{S-S_0}{C}\right)\left(\frac V{V_0}\right)^{-\kappa/C},
\qquad U(S,V)=E_0+C(T(S,V)-T_0).
$$
定义域是 $S\in\mathbb R,V>0$。求 $F$、$G$ 与两种响应系数，并检验热容差。

**解。** 对反解出来的 $U$ 求偏导得到 $U_S=T$、$U_V=-\kappa T/V$，再求导得到
$$
a=\frac TC,\qquad b=-\frac{\kappa T}{CV},\qquad
c=\frac{\kappa(1+\kappa/C)T}{V^2},\qquad D_U=\frac{\kappa T^2}{CV^2}>0.
$$
于是可用定理 4.2。给定 $T,V>0$，相应的 $S$ 为命题 3.3 的公式，所以
$$
F(T,V)=E_0+C(T-T_0)-T\left(S_0+C\log\frac T{T_0}+\kappa\log\frac V{V_0}\right).
$$
给定 $T,p>0$，只可能有 $V=\kappa T/p$，这总是一个正体积，故
$$
G(T,p)=F(T,\kappa T/p)+\kappa T.
$$
可从 $V(T,p)=\kappa T/p$ 直接读出 $\alpha=1/T$、$\chi_T=1/p$。于是 $TV\alpha^2/\chi_T=pV/T=\kappa$，与第三章由两类可逆支路得出的热容差完全相同。偏导 $\partial F/\partial V=-\kappa T/V$ 也重新给出了压强方程，说明换势没有改变原来的平衡态。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（耦合的二次模型）。** 用无量纲坐标 $S,V\in(0,2)$，令 $x=S-1$、$y=V-1$，
$$
U(S,V)=5x-5y+\tfrac12(2x^2+2xy+3y^2).
$$
证明它满足定义 4.1，求 $(S,V)=(1,1)$ 处的 $C_V,C_p,\alpha,\chi_T$。再找出控制值 $(T,p)=(6,4)$ 对应的状态，并计算 $G(6,4)$。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（没有热膨胀的模型）。** 设 $I$ 为开区间，$u\in C^2(I)$ 满足 $u'>0,u''>0$，取常数 $A,\eta>0$，令 $U(S,V)=u(S)+AV^{-\eta}$，$S\in I,V>0$。求压强、$\chi_T$ 以及 $C_p-C_V$。解释何以这个有正压强的系统仍可没有等压体膨胀。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（有限的下确界，却没有对应状态）。** 在 $0<S<1,\ 1<V<2$ 上，使用无量纲表示 $U(S,V)=e^S+V^2/2-4V$。固定任意允许的 $V$，求函数 $U(S,V)-TS$ 对 $S$ 的下确界（$T>0$），并说明在哪些 $T$ 取到。因此定理 4.2 的 $F(T,V)$ 究竟在什么范围表示真实的内部最小点？

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（隔热压缩与等温压缩）。** 在定义 4.1 的状态处，另定义 $\chi_S=-V^{-1}(\partial V/\partial p)_S$。证明
$$
\chi_S/\chi_T=C_V/C_p,
$$
从而 $0<\chi_S\le\chi_T$。对常热容理想气体，直接沿第三章的绝热压强曲线再算一次 $\chi_S$，核对比值。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（严格凸也可能不够）。** 取无量纲状态 $-1/2<S<1/2$、$1<V<3$，令
$$
U(S,V)=2S+S^4+\tfrac12(V-2)^2-2(V-2).
$$
证明 $U$ 严格凸且 $U_S>0$，但定义 4.1 的正定条件在 $S=0$ 失效。固定 $V$，求 $T$ 在 $2$ 附近时唯一的最小点和 $\min_S[U(S,V)-TS]$，并检验这个变换在 $T=2$ 是否仍有二阶导数。

</div>
