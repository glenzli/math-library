# 第十一章　反应能走多远，温度和压强怎样改变平衡

混合物在给定温度和压强下，未必能任意减少某一个组分而不动其他组分。一次反应只能沿化学计量允许的方向改变量，例如每消耗两份 $A$，便产生一份 $B$。第九章的化学势给出了每个组分变化的自由能代价；把它们按反应方向相加，才知道反应往哪边走。这个和为零只是平衡候选。要保证它是唯一的稳定平衡，还要沿允许的组成变化计算曲率。

## 11.1 化学计量把平衡缩成一维极小化

考虑只有一个独立反应方向的理想气体混合物。设 $\nu_i$ 是有符号化学计量数：生成的一侧为正，消耗的一侧为负，惰性组分为零。以 $\xi$ 表示反应进度，令
$$
N_i(\xi)=N_i^0+\nu_i\xi,\qquad N(\xi)=\sum_iN_i(\xi),\qquad
\Delta\nu=\sum_i\nu_i .
$$
假定 $\nu$ 同时含有正、负分量，且存在一个进度使所有 $N_i>0$。这样的进度集合是一个非空有界开区间。固定温度 $T>0$、总压 $p>0$ 和参考压力 $p^\circ>0$，写各组分分压 $p_i=pN_i/N$，标准化学势 $\mu_i^\circ(T)=\mu_i^*(T,p^\circ)$。第九章给
$$
\mu_i=\mu_i^\circ(T)+RT\log(p_i/p^\circ).
$$
于是 $dG/d\xi=\sum_i\nu_i\mu_i$，也就是反应 Gibbs 自由能。

**定理 11.1（理想单反应的内部唯一平衡）。** 在上述假设下，$G(\xi)$ 在允许区间内严格凸，在其闭包上连续延拓并有唯一的最小值点 $\xi_{\rm eq}$，且该点在内部。它由
$$
Q(\xi,p)=K(T),\qquad
Q(\xi,p)=\prod_i (p_i/p^\circ)^{\nu_i},\qquad
K(T)=\exp\!\left(-\frac{\sum_i\nu_i\mu_i^\circ(T)}{RT}\right)
\tag{11.1}
$$
唯一刻画，其中零指数的因子可略去。

**证明。** 由第九章的广延性，$G=\sum_i N_i\mu_i$，所以从 $N_i\log N_i$ 在零处连续延拓，可以延拓 $G$。允许区间每端都至少有一个正量组分未消失：左端能消失的只有 $\nu_i>0$ 的组分，右端只有 $\nu_i<0$ 的组分，正负两组都不空。故总量 $N$ 在两端仍为正。对内部点计算
$$
\begin{aligned}
G'(\xi)&=\sum_i\nu_i\mu_i^\circ(T)+RT\log Q(\xi,p),\\
G''(\xi)&=RT\left(\sum_i \frac{\nu_i^2}{N_i}
                  -\frac{(\Delta\nu)^2}{N}\right).
\end{aligned}
\tag{11.2}
$$
Cauchy–Schwarz 作用在 $(\nu_i/\sqrt{N_i})_i$ 和 $(\sqrt{N_i})_i$ 上，括号非负。等号要求 $\nu_i=cN_i$ 对每个 $i$ 成立，这与 $\nu$ 有正负两种分量冲突，故严格为正。左端有至少一个 $\nu_i>0$ 的组分趋零，$G'\to-\infty$，其余趋零项同号；右端有至少一个 $\nu_i<0$ 的组分趋零，$G'\to+\infty$。所以 $G'$ 在中间恰有一零点，此点给唯一全局极小值；将 $G'=0$ 重写即得（11.1）。

在 $\xi<\xi_{\rm eq}$ 的内部，$G'<0$，增加进度使自由能下降；在另一侧结论相反。这是平衡和局部热力学驱动力的结论，不给从某个初态达到平衡所需的时间。

## 11.2 增压改变哪个量，不改变哪个量

**命题 11.2（平衡进度的压力导数）。** 固定 $T,N_i^0$ 及反应方向，在定理 11.1 的假设下有
$$
\frac{d\xi_{\rm eq}}{d\log(p/p^\circ)}
   =-\frac{RT\,\Delta\nu}{G''(\xi_{\rm eq})}. \tag{11.3}
$$

**证明。** 在组成固定时，$\log Q=\Delta\nu\log(p/p^\circ)+\sum_i\nu_i\log(N_i/N)$。所以 $G'$ 对 $\log(p/p^\circ)$ 的偏导是 $RT\Delta\nu$。它对 $\xi$ 的偏导又严格为正，隐函数定理允许对 $G'(\xi_{\rm eq},p)=0$ 求导，给上式。

在本模型里，压缩使平衡朝总摩尔数减少的方向移动。若 $\Delta\nu=0$，$Q$ 的压力因子直接消失，平衡组成与总压无关。$K$ 始终是由标准化学势和温度决定的无量纲数，不是“增压使 $K$ 改变”。

**例题 11.3（形式反应 $2A\rightleftharpoons B$）。** 从 $2$ 个计量单位的 $A$ 和零 $B$ 出发，按同一单位计物质的量，则 $N_A=2(1-\xi)$、$N_B=\xi$、$N=2-\xi$，内部进度是 $0<\xi<1$。代入反应商并令 $Q=K$，得
$$
\frac{Kp}{p^\circ}=\frac{\xi(2-\xi)}{4(1-\xi)^2},\qquad
\xi_{\rm eq}=1-\left(1+4Kp/p^\circ\right)^{-1/2}.
$$
它随 $p$ 严格增加，与 $\Delta\nu=-1$ 的导数符号一致。参考进度 $\xi=0$ 可以在边界；定理只要求存在一个正组成的内部点，而不是要求参考状态本身有每个组分。

## 11.3 改温度时，由反应焓决定平衡常数的斜率

设标准化学势在某温度区间可微，定义标准偏摩尔焓 $h_i^\circ(T)=\mu_i^\circ(T)-T(\mu_i^\circ)'(T)$。这与固定参考压力的 $\mu_i^\circ=h_i^\circ-Ts_i^\circ$、$(\mu_i^\circ)'=-s_i^\circ$ 相容。记 $\Delta_{\rm r}h^\circ(T)=\sum_i\nu_i h_i^\circ(T)$。

**命题 11.4（van 't Hoff 方程）。** 对（11.1）的标准平衡常数，
$$
\frac{d\log K(T)}{dT}=\frac{\Delta_{\rm r}h^\circ(T)}{RT^2}. \tag{11.4}
$$

**证明。** 将（11.1）取对数，并在参考压力固定时对 $T$ 求导：
$$
\frac{d}{dT}\left(-\frac{\sum_i\nu_i\mu_i^\circ(T)}{RT}\right)
=\frac{\sum_i\nu_i[\mu_i^\circ(T)-T(\mu_i^\circ)'(T)]}{RT^2}.
$$
右边就是命题所述。若反应标准焓在 $[T_1,T_2]$ 上恰为常数 $H^\circ$，积分给 $\log[K(T_2)/K(T_1)]=(H^\circ/R)(1/T_1-1/T_2)$。若反应焓变化不可忽略，就必须积分 $ \Delta_{\rm r}h^\circ(T)/(RT^2)$，而不是把某一点的数值直接当成区间常数。

[MIT 的反应气体混合物平衡课程](https://ocw.mit.edu/courses/3-020-thermodynamics-of-materials-spring-2021/resources/mit3_020s21_lecture_14_1080p_v2_mp4/) 可对照理想气体的 Gibbs 极小化、反应商及温压效应。本章限于单相、理想组成和一个反应方向；同时出现相分离或未知活度时，严格凸性需要重新检查。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**11.1** 对 $A\rightleftharpoons B$，初量为 $a,b>0$，写出唯一平衡进度及两组分平衡的摩尔比例。解释为何不依赖总压。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 对例题 11.3，问平衡时恰好消耗一半 $A$ 需要什么总压，并从显式进度求压力导数，核对命题 11.2 的符号。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 在一个有惰性组分的单反应理想气体中，固定 $T,p$，增加惰性组分的量 $N_{\rm in}$，求 $d\xi_{\rm eq}/dN_{\rm in}$。若改为固定 $T,V$，且使用理想气体分压 $p_i=N_iRT/V$，结论有什么不同？

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 在温度区间内有恒定的 $\Delta_{\rm r}h^\circ=R\vartheta$，其中 $\vartheta>0$ 具有温度单位。已知 $K(T_1)=K_1$，求 $K(T_2)$，并说明 $T_2>T_1$ 时常数如何变化。

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 在一份给定的正组成上，选取 $p$ 与 $V$ 使 $pV=NRT$。比较恒温定压下反应的 $G'$、$G''$，和恒温定容下 Helmholtz 自由能在同一进度方向的两阶导数。为什么一阶相同不能推出二阶相同？

</div>
