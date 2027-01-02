# 第一百零九章　加权反射扩散的 Fisher 信息耗散与对数 Sobolev 不等式

第99章从分位函数的位移凸性得到对数 Sobolev 不等式。第108章已经严谨构造了任意光滑势能上的反射谱半群，此时可以另从扩散方程自身推导曲率控制：先计算 Fisher 信息的导数，再将其在时间上积分得到熵不等式。这条路线进一步给出整个热流的熵与 Fisher 信息衰减，并为下一章的超收缩提供直接输入。

## 109.1 谱正则化与正密度

取 $I=[0,1]$，假设 $V\in C^\infty(I)$，参考概率为 $d\gamma=r dx$、$r=Z^{-1}e^{-V}$，生成元 $L=\partial_x^2-V'\partial_x$，Neumann 边界。设 $P_t$ 为第108章构造的自伴、保常数、保质量、保非负谱半群。

对 $f\in L^2(\gamma)$，在 $t>0$ 时谱展开说明任意整数 $k\ge0$，
$$
\sum_{j\ge0}(1+\lambda_j)^{2k+1}e^{-2t\lambda_j}|\langle f,\phi_j\rangle_\gamma|^2<\infty.
$$
因第108章本征函数在能量内积下完备且 $a(\phi_i,\phi_j)=(1+\lambda_j)\delta_{ij}$，此式给 $L^kP_tf\in H^1$，这里 $L^k$ 可先按谱乘子 $(-\lambda_j)^k$ 定义。取有限谱截断传递到能量弱式，得对每个 $k$，$u_k=L^kP_tf$ 满足弱方程 $(r u_k')'=r u_{k+1}$ 且导数边界零。右端 $r u_{k+1}$ 连续，故 $r u_k'$ 有 $C^1$ 代表，给 $u_k\in C^2$；利用 $u_k''=u_{k+1}+V'u_k'$ 及系数光滑，反复提升所有 $u_k$ 的空间正则性。由谱乘子关于 $t$ 的微分和任意正时间下的上述估计，时间导数 $\partial_t^jP_tf=L^jP_tf$，在任意远离零的紧时间区间内这些正则性及连续性都成立（先在加权 $H^1$ 中由谱支配，再由微分方程提升）。因此以下计算在任意 $t>0$ 是经典计算，不必假设初值已有高阶边界相容性。

现在先取 $h_0\in H^1$ 且 $0<c\le h_0\le C<\infty$，令 $h_t=P_th_0$。正性及 $P_t1=1$ 给 $c\le h_t\le C$，且 $\gamma(h_t)=M=\gamma(h_0)$ 保持。由于一维 $H^1$ 连续嵌入 $C(I)$，谱展开还给 $t\downarrow0$ 时 $h_t\to h_0$ 在 $H^1$ 及一致范数，故可将正时间恒等式取极限至零。

## 109.2 熵及 Fisher 信息的精确耗散

定义（不要求质量一）
$$
\operatorname{Ent}_\gamma(h)=\int h\log\frac h{\gamma(h)}d\gamma,\qquad
\mathcal I_\gamma(h)=\int\frac{(h')^2}{h}d\gamma .
$$
令 $q=\log h_t$。有 $q'=h_t'/h_t$，$q_t=Lq+(q')^2$，且 $q'=0$ 于两端。由保质量和 Neumann 分部积分，
$$
\frac d{dt}\operatorname{Ent}_\gamma(h_t)
=\int(1+\log h_t)Lh_t\,d\gamma
=-\int h_t(q')^2d\gamma=-\mathcal I_\gamma(h_t).
$$
下一步计算 Fisher 导数。因为 $q$ 满足上述对数方程，
$$
\begin{aligned}
\frac d{dt}\mathcal I_\gamma(h_t)
&=\int Lh_t (q')^2d\gamma+2\int h_t q'(q_t)'d\gamma\\
&=-2\int h_t(q')^2q''d\gamma+
2\int h_t q'(Lq)'d\gamma+4\int h_t(q')^2q''d\gamma.
\end{aligned}
$$
这里第一项用 $h_t'=h_tq'$。另一方面 $(Lq)'=Lq'-V''q'$，对 $Lq'$ 分部积分，其测试函数 $h_tq'$ 在边界零，因此没有边界项：
$$
\int h_tq'Lq'\,d\gamma=-\int(h_tq')'q''d\gamma
=-\int h_t((q')^2q''+(q'')^2)d\gamma.
$$
代回，上述三次项完全抵消，得到
$$
\boxed{\frac d{dt}\mathcal I_\gamma(h_t)
=-2\int h_t\big((q'')^2+V''(q')^2\big)d\gamma.}
$$
这正是一维 Bakry–Émery 型 Fisher 耗散的具体反射形式。Neumann 条件在两次分部积分中分别保证边界项为零，不能将不相容边界下的形式运算当成同一公式。

## 109.3 正曲率给出对数 Sobolev 不等式

假设 $V''\ge\kappa>0$。由上式及微分不等式，
$$
\mathcal I_\gamma(P_th)\le e^{-2\kappa(t-s)}\mathcal I_\gamma(P_sh),\quad t\ge s>0.
$$
对前述正且 $H^1$ 初值，Fisher 在 $t\downarrow0$ 连续：分子导数在 $L^2$ 收敛，分母由共同下界及一致收敛可取极限，因此取 $s=0$ 亦成立。

由谱展开及谱隙 $\lambda_1>0$，有 $P_th\to M$ 于 $L^2(\gamma)$；在统一的上下界 $[c,C]$ 内，函数 $u\mapsto u\log(u/M)$ Lipschitz，故熵趋零。积分熵耗散公式，
$$
\operatorname{Ent}_\gamma(h)=\int_0^\infty\mathcal I_\gamma(P_th)dt
\le\frac1{2\kappa}\mathcal I_\gamma(h).
$$
对任意实函数 $f\in H^1$，令 $h_\epsilon=f^2+\epsilon>0$。它属于 $H^1$ 且有正下界，有
$$
\mathcal I_\gamma(h_\epsilon)=\int\frac{4f^2(f')^2}{f^2+\epsilon}d\gamma
\le4\int(f')^2d\gamma .
$$
当 $\epsilon\downarrow0$，由 $f$ 有界及 $u\log u$ 在零端以零连续延拓，熵收敛至 $\operatorname{Ent}_\gamma(f^2)$；若 $f=0$ 恒成立并按熵为零处理。于是得到完整能量形式
$$
\boxed{\operatorname{Ent}_\gamma(f^2)\le\frac2\kappa\int(f')^2d\gamma,\qquad f\in H^1.}
$$
这与第99章的曲率对数 Sobolev 界常数一致，但论证使用了扩散谱半群而非运输位移。

## 109.4 熵指数衰减与非凸势下估计的限制

仍取 $h$ 为正且有界的 $H^1$ 概率相对密度，$h_t=P_th$。将刚才的熵–Fisher 界作用于 $h_t$（或取 $f=\sqrt{h_t}$），得到
$$
\operatorname{Ent}_\gamma(h_t)\le e^{-2\kappa t}\operatorname{Ent}_\gamma(h),
\qquad
\mathcal I_\gamma(h_t)\le e^{-2\kappa t}\mathcal I_\gamma(h).
$$
前者由 $\operatorname{Ent}'=-\mathcal I\le-2\kappa\operatorname{Ent}$，后者直接由曲率 Fisher 恒等式。若 $h\in L^2$ 非负且 $\gamma(h)=1$，可以用非负 $H^1$ 有界函数加小正量、再归一化逼近它于 $L^2$（光滑逼近后取正部是 $L^2$ 收缩，并保 $H^1$）。$P_t$ 的 $L^2$ 收缩给对应时刻的 $L^2$ 逼近。熵在非负 $L^2$ 收敛下连续：$u\log u$ 在有界区间一致连续，尾部可由 $|u\log u|\le o(u^2)$ 在无穷端统一处理，零端连续。因此上述熵衰减延拓至所有这种平方可积概率相对密度。本章不再以未验证的强初值 Fisher 范数表述一般密度的第二个衰减式。

若只能保证 $V''\ge-K$、$K\ge0$，同一精确恒等式仍给 $\mathcal I_\gamma(P_th)\le e^{2Kt}\mathcal I_\gamma(h)$，但该上界不能直接积分到无穷得到有限的对数 Sobolev 常数。有限区间上的参考密度仍可能具有对数 Sobolev 界，可用其他比较方法得到；本章曲率证明明确要求 $\kappa>0$。

## 习题

<div data-mb-exercise="ch109-ex01">

利用谱展开说明正时间解的 $H^1$ 任意阶生成元正则性，再由一维弱微分方程提升到经典 Neumann 解。

</div>
<div data-mb-exercise="ch109-ex02">

推导对数演化方程与熵耗散，完整计算 Fisher 导数及其边界项。

</div>
<div data-mb-exercise="ch109-ex03">

在 $V''\ge\kappa>0$ 假设下通过时间积分推导熵–Fisher 界与 $f^2$ 的对数 Sobolev 不等式。

</div>
<div data-mb-exercise="ch109-ex04">

证明概率相对密度的熵与 Fisher 指数衰减。说明怎样把熵衰减扩展到平方可积非负初值。

</div>
<div data-mb-exercise="ch109-ex05">

当势能 $V(x)=\kappa(x-\tfrac12)^2/2$ 时，写出 Fisher 恒等式，推导 $e^{-2\kappa t}$ 上界；当只知 $V''\ge-K$ 时说明同一计算能给何种有限时间上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
