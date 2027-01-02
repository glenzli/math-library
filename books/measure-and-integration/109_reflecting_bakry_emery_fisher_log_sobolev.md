# 第一百零九章　加权反射扩散的 Fisher 信息耗散与对数 Sobolev 不等式

第99章由分位数函数的位移凸性证明了对数 Sobolev 不等式。这里在第108章构造的加权反射谱半群上进行另一证明：计算 Fisher 信息的时间导数，结合势函数的曲率下界并积分熵耗散恒等式，导出对数 Sobolev 不等式及其对应的熵与 Fisher 信息指数衰减界。这些结果将在下一章用于建立超收缩性质。

## 109.1 谱半群的正时间正则性及正下界

取 $I=[0,1]$，假设 $V\in C^\infty(I)$，参考概率测度为 $d\gamma=r dx$、$r=Z^{-1}e^{-V}$，生成元 $L=\partial_x^2-V'\partial_x$，满足 Neumann 边界条件。设 $P_t$ 为第108章构造的自伴、保持常数、质量及非负性的谱半群。

对 $f\in L^2(\gamma)$，由 Parseval 恒等式及 $(1+\lambda)^{2k+1}e^{-2t\lambda}$ 对 $\lambda\ge0$ 的有界性，谱展开给出对任意 $t>0$ 及任意整数 $k\ge0$，
$$
\sum_{j\ge0}(1+\lambda_j)^{2k+1}e^{-2t\lambda_j}|\langle f,\phi_j\rangle_\gamma|^2<\infty.
$$
因第108章特征函数在能量内积下完备且 $a(\phi_i,\phi_j)=(1+\lambda_j)\delta_{ij}$，可得 $L^kP_tf\in H^1$，这里 $L^k$ 可先按谱乘子 $(-\lambda_j)^k$ 定义。先对有限谱截断建立能量弱式，再取极限，得对每个 $k$，$u_k=L^kP_tf$ 满足 $\int u_k'v'd\gamma=-\int u_{k+1}v\,d\gamma$（任意 $v\in H^1$）。取内部测试得分布方程 $(r u_k')'=r u_{k+1}$，再由任意端点值的测试函数得到零导数边界条件。因一维 $H^1$ 有连续代表，右端 $r u_{k+1}$ 连续；分布原函数与经典原函数相差常数，故 $r u_k'$ 有 $C^1$ 代表，从而 $u_k\in C^2$；利用 $u_k''=u_{k+1}+V'u_k'$ 及系数光滑，逐阶提高所有 $u_k$ 的空间正则性。由谱乘子关于 $t$ 的微分和任意正时间下的上述估计，时间导数 $\partial_t^jP_tf=L^jP_tf$，在任意远离零的紧时间区间内这些正则性及连续性都成立（先在加权 $H^1$ 中通过支配收敛定理，再利用微分方程提升正则性）。因此以下计算在任意 $t>0$ 均在经典导数意义下成立，不必假设初值已有高阶边界相容性。

现在先取 $h_0\in H^1$ 且 $0<c\le h_0\le C<\infty$，令 $h_t=P_th_0$。由正性及 $P_t1=1$ 可得 $c\le h_t\le C$，且 $\gamma(h_t)=M=\gamma(h_0)$ 保持。由于一维 $H^1$ 连续嵌入 $C(I)$，谱展开还表明 $t\downarrow0$ 时 $h_t\to h_0$ 于 $H^1$ 及一致范数，故可将正时间恒等式在相应连续性条件下延至零时刻。

## 109.2 熵耗散与 Fisher 信息耗散恒等式

对具有正下界的正函数 $h$ 定义下列两个泛函（不要求质量归一化）：
$$
\operatorname{Ent}_\gamma(h)=\int h\log\frac h{\gamma(h)}d\gamma,\qquad
\mathcal I_\gamma(h)=\int\frac{(h')^2}{h}d\gamma .
$$
令 $q=\log h_t$。有 $q'=h_t'/h_t$，$q_t=Lq+(q')^2$，且 $q'=0$ 在两端成立。由质量守恒性和 Neumann 边界条件下的分部积分公式，
$$
\frac d{dt}\operatorname{Ent}_\gamma(h_t)
=\int(1+\log h_t)Lh_t\,d\gamma
=-\int h_t(q')^2d\gamma=-\mathcal I_\gamma(h_t).
$$
下面进一步计算 Fisher 信息的时间导数。由 $q$ 满足的对数演化方程，
$$
\begin{aligned}
\frac d{dt}\mathcal I_\gamma(h_t)
&=\int Lh_t (q')^2d\gamma+2\int h_t q'(q_t)'d\gamma\\
&=-2\int h_t(q')^2q''d\gamma+
2\int h_t q'(Lq)'d\gamma+4\int h_t(q')^2q''d\gamma.
\end{aligned}
$$
第一项的计算利用 $h_t'=h_tq'$。另一方面 $(Lq)'=Lq'-V''q'$，对 $Lq'$ 分部积分，相应的测试函数 $h_tq'$ 在边界处为零，故边界项消失：
$$
\int h_tq'Lq'\,d\gamma=-\int(h_tq')'q''d\gamma
=-\int h_t((q')^2q''+(q'')^2)d\gamma.
$$
代回，含三个导数因子的交叉项相消，得到
$$
\boxed{\frac d{dt}\mathcal I_\gamma(h_t)
=-2\int h_t\big((q'')^2+V''(q')^2\big)d\gamma.}
$$
上述恒等式为一维反射边界条件下的 Bakry–Émery 型 Fisher 信息耗散公式。两次分部积分中均需利用相应的 Neumann 边界条件消去边界项。

## 109.3 正曲率下的对数 Sobolev 不等式

假设 $V''\ge\kappa>0$。对第109.1节的有严格正下界的 $H^1$ 初值 $h$，由上式得到 $\mathcal I'\le-2\kappa\mathcal I$，从而
$$
\mathcal I_\gamma(P_th)\le e^{-2\kappa(t-s)}\mathcal I_\gamma(P_sh),\quad t\ge s>0.
$$
对前述具有正下界的 $H^1$ 初值，Fisher 信息在 $t\downarrow0$ 连续：弱导数在 $L^2$ 收敛，分母具有共同正下界且一致收敛，因而 Fisher 积分收敛，因此取 $s=0$ 亦成立。

由谱展开及谱隙 $\lambda_1>0$，有 $P_th\to M$ 于 $L^2(\gamma)$；在共同值域 $[c,C]$ 内，函数 $u\mapsto u\log(u/M)$ 为 Lipschitz 函数，故熵趋于零。在时间上积分熵耗散恒等式，
$$
\operatorname{Ent}_\gamma(h)=\int_0^\infty\mathcal I_\gamma(P_th)dt
\le\frac1{2\kappa}\mathcal I_\gamma(h).
$$
对任意实值函数 $f\in H^1$，令 $h_\epsilon=f^2+\epsilon>0$。该函数属于 $H^1$ 且有正下界，有
$$
\mathcal I_\gamma(h_\epsilon)=\int\frac{4f^2(f')^2}{f^2+\epsilon}d\gamma
\le4\int(f')^2d\gamma .
$$
当 $\epsilon\downarrow0$，由 $f$ 有界及 $u\log u$ 在零处连续延拓为零，且 $\gamma(f^2+\epsilon)\log\gamma(f^2+\epsilon)\to\gamma(f^2)\log\gamma(f^2)$，因此熵收敛至 $\operatorname{Ent}_\gamma(f^2)$；零函数 $f=0$ 时按熵为零的约定直接成立。于是得到能量形式的对数 Sobolev 不等式
$$
\boxed{\operatorname{Ent}_\gamma(f^2)\le\frac2\kappa\int(f')^2d\gamma,\qquad f\in H^1.}
$$
这与第99章的曲率对数 Sobolev 界常数一致，但证明基于扩散半群的耗散，而非位移凸性。

## 109.4 熵指数衰减及非正曲率下的估计

仍设 $V''\ge\kappa>0$；取 $h$ 为具有严格正下界和有限上界的 $H^1$ 相对概率密度，$h_t=P_th$。将上一节的熵–Fisher 界应用于 $h_t$（或取 $f=\sqrt{h_t}$），得到
$$
\operatorname{Ent}_\gamma(h_t)\le e^{-2\kappa t}\operatorname{Ent}_\gamma(h),
\qquad
\mathcal I_\gamma(h_t)\le e^{-2\kappa t}\mathcal I_\gamma(h).
$$
第一式由微分不等式 $\operatorname{Ent}'=-\mathcal I\le-2\kappa\operatorname{Ent}$ 及时间积分得出，第二式由曲率 Fisher 恒等式。若 $h\in L^2$ 非负且 $\gamma(h)=1$，可用非负 $H^1$ 有界函数加趋零的正数、再归一化逼近它于 $L^2$（光滑函数的正部截断在 $L^2$ 中为收缩映射，且保持 $H^1$）。$P_t$ 的 $L^2$ 收缩给各固定时刻相应的 $L^2$ 逼近。熵在非负 $L^2$ 收敛下连续：该收敛蕴含依测度收敛、$L^2$ 范数统一有界及总质量收敛；函数 $u\log u$ 连续延拓至零值，且 $|u\log u|/u^2\to0$ 当 $u\to\infty$，故可统一控制大值部分，再由有界连续截断的积分收敛和质量修正项连续性得到熵收敛。因此上述熵衰减界推广至所有这种平方可积概率相对密度。不对一般平方可积初值断言从零时刻起的有限 Fisher 信息衰减估计。

对具有上述正下界及 $H^1$ 正则性的初值，若只有下界 $V''\ge-K$、$K\ge0$，同一恒等式仍给出 $\mathcal I_\gamma(P_th)\le e^{2Kt}\mathcal I_\gamma(h)$，但该上界不能直接在无穷时间区间上积分得到有限的对数 Sobolev 常数。有限区间上的参考密度仍可能具有对数 Sobolev 界，可用其他比较方法得到；本章曲率证明需要 $\kappa>0$。

## 109.5 习题

<div data-mb-exercise="ch109-ex01">

利用谱展开说明正时间解的 $H^1$ 关于任意次生成元幂的正则性，再由一维弱微分方程提升到满足 Neumann 边界条件的经典解。

</div>
<div data-mb-exercise="ch109-ex02">

推导对数演化方程与熵耗散，计算 Fisher 信息的时间导数并说明相关边界项为何消失。

</div>
<div data-mb-exercise="ch109-ex03">

在 $V''\ge\kappa>0$ 假设下通过时间积分推导熵–Fisher 界与 $f^2$ 的对数 Sobolev 不等式。

</div>
<div data-mb-exercise="ch109-ex04">

在第109.4节的正曲率和初值条件下，证明相对概率密度的熵与 Fisher 信息指数衰减。并将熵衰减估计推广至平方可积非负初值。

</div>
<div data-mb-exercise="ch109-ex05">

当势能 $V(x)=\kappa(x-\tfrac12)^2/2$ 时，写出 Fisher 恒等式，推导 $e^{-2\kappa t}$ 上界；当只知 $V''\ge-K$ 时说明同一计算能给何种有限时间上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
