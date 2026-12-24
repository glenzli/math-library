# 第一百零八章 加权反射扩散的紧预解算子、谱半群与弱解唯一性

上一章证明了一维加权 Poincaré 不等式并为光滑密度导出平方误差衰减。一般势能下不再有直接的镜像 Gaussian 公式，因此如果只做形式的分部积分，就没有说明非光滑初值怎样产生真正的热流。本章使用加权 Hilbert 空间上的能量型构造紧预解算子，由其正交谱得到反射扩散半群，严格验证保质量、非负性及谱衰减。随后借特征函数在连续测试中的稠密性，证明弱积分方程的概率解唯一，并辨认前面由 JKO 得到的相应曲线。

## 108.1 加权能量内积与紧预解算子

取 $I=[0,1]$、$V\in C^2(I)$，$d\gamma=r dx$ 同上一章。令 $\mathcal H=L^2(\gamma)$，$\mathcal V=H^1(0,1)$，能量内积
$$
a(u,v)=\int(uv+u'v')d\gamma .
$$
以下用实函数表述；复值情形可取共轭的 Hilbert 内积。密度与其逆有界，所以 $\mathcal V$ 在此内积完备，且在 $\mathcal H$ 中稠密（通常连续或光滑函数的逼近适用同等权）。对任意 $f\in\mathcal H$，$v\mapsto\langle f,v\rangle_\gamma$ 是 $\mathcal V$ 上有界泛函（因为 $\|v\|_\gamma\le\sqrt{a(v,v)}$）。Riesz 表示定理给唯一 $u=Kf\in\mathcal V$，满足
$$
a(u,v)=\langle f,v\rangle_\gamma,\qquad v\in\mathcal V .
$$
取 $v=u$，得到 $\|u\|_{\mathcal V}^2\le\|f\|_\gamma\|u\|_\gamma\le\|f\|_\gamma\|u\|_{\mathcal V}$，故 $\|Kf\|_{\mathcal V}\le\|f\|_\gamma$。对一维区间 $H^1$ 函数取绝对连续代表，有 $\|u\|_\infty\le\|u\|_{L^2(dx)}+\|u'\|_{L^2(dx)}$（选某点 $|u|\le\|u\|_2$，再积分导数），且
$$
|u(x)-u(y)|\le\|u'\|_{L^2(dx)}|x-y|^{1/2}.
$$
故单位球像 $K(B_\mathcal H)$ 在连续函数空间中一致有界且等度连续，由 Arzelà–Ascoli 定理相对紧。这说明作为 $\mathcal H\to\mathcal H$ 的算子 $K$ 紧。

对于 $f,g\in\mathcal H$，用 $a(Kf,Kg)$ 的两种写法得 $\langle f,Kg\rangle_\gamma=\langle Kf,g\rangle_\gamma$，故 $K$ 自伴。取 $v=Kf$ 得 $\langle f,Kf\rangle_\gamma=a(Kf,Kf)\ge0$，若 $Kf=0$，则 $\langle f,v\rangle_\gamma=0$ 对所有稠密的 $\mathcal V$ 成立，故 $f=0$。所以 $K$ 正且单射，范数不超过一。它是反射扩散的 $(I-L)^{-1}$ 型预解算子，不过目前从能量型定义出发，不需先定义一个经典微分算子的闭定义域。

## 108.2 特征基与 Neumann 本征方程

应用紧自伴谱定理（泛函分析的标准结果），$K$ 有一组 $\mathcal H$ 的正交归一基 $(\phi_j)$，对应正特征值 $\mu_j\in(0,1]$，无限序列趋零，重数有限。定义 $\lambda_j=\mu_j^{-1}-1\ge0$，则从 $K\phi_j=\mu_j\phi_j$ 得 $\phi_j\in\mathcal V$ 且
$$
\int\phi_j'v'\,d\gamma=\lambda_j\int\phi_j v\,d\gamma
\qquad(v\in\mathcal V).
$$
用内部紧支撑光滑测试可识别分布方程 $(r\phi_j')'=-\lambda_jr\phi_j$。因 $\phi_j\in H^1$ 在区间有连续代表，右端连续，故 $r\phi_j'$ 有 $C^1$ 代表，从而 $\phi_j\in C^2$。再对一般 $v\in H^1$ 分部积分，上述方程迫使 $[r\phi_j'v]_0^1=0$；可独立指定 $v$ 的两个端点取值，所以 $\phi_j'(0)=\phi_j'(1)=0$。也即
$$
L\phi_j=\phi_j''-V'\phi_j'=-\lambda_j\phi_j .
$$
常数一是 $\lambda=0$ 的归一特征函数 $\phi_0=1$，因为 $\gamma$ 是概率。若 $\lambda=0$，取 $v=\phi$ 得 $\int|\phi'|^2d\gamma=0$，只可能是常数，故零特征值简单。其他特征函数正交于常数且有零均值，上一章的 Poincaré 界给
$$
\lambda_j=\int(\phi_j')^2d\gamma\ge\lambda_0^{\rm lb}>0,\qquad j\ge1,
$$
其中可取 $\lambda_0^{\rm lb}=\pi^2e^{-\operatorname{osc}(V)}$，若有正曲率下界还可以取更大者。适当按 $\lambda_j$ 非减排列，记最小正值为 $\lambda_1$。

这些特征函数的有限线性组合还在 $\mathcal V$（能量内积）中稠密。事实上若 $u\in\mathcal V$ 与所有 $\phi_j$ 关于 $a$ 正交，则
$$
0=a(u,\phi_j)=(1+\lambda_j)\langle u,\phi_j\rangle_\gamma ,
$$
故所有 Hilbert Fourier 系数零，$u=0$，由正交补判据得稠密性。因为 $\mathcal V$ 连续嵌入 $C(I)$ 且光滑函数在 $C(I)$ 一致稠密，此有限特征函数张成也在 $C(I)$ 一致稠密。这一加强将允许用余弦谱情形以外的一般特征函数来确定概率测度。

## 108.3 谱半群、正性及保质量

对于任意 $f\in\mathcal H$ 定义
$$
P_t f=\sum_{j\ge0}e^{-\lambda_j t}\langle f,\phi_j\rangle_\gamma\phi_j,\qquad t\ge0.
$$
在 $\mathcal H$ 中收敛，由 Parseval 它是收缩；逐项乘法给 $P_tP_s=P_{t+s}$，$P_0=I$，支配收敛给时间上的强连续性。显然 $P_t1=1$、$\int P_t f\,d\gamma=\int f\,d\gamma$，且每个 $P_t$ 自伴。为严格证明非负性，采用正的隐式 Euler 近似而非仅由谱正性猜测。

对任意 $\tau>0$，用与 108.1 类似的 Riesz 论证构造 $J_\tau f=u$，满足
$$
\int uv\,d\gamma+\tau\int u'v'\,d\gamma=\int fv\,d\gamma .
$$
若 $f\ge0$，取 $v=u_-=\max(-u,0)\in H^1$。一维绝对连续函数的截断链式法则给 $u_-'=-u'$ 在 $\{u<0\}$、其余几乎处处零（在零水平集导数几乎处处零）。所以左端为 $-\|u_-\|_\gamma^2-\tau\|u_-'\|_\gamma^2\le0$，右端非负，故 $u_-=0$，$J_\tau f\ge0$。用常数测试则保质量。另一方面以 $\phi_j$ 为测试可得 $J_\tau$ 的谱乘子为 $(1+\tau\lambda_j)^{-1}$。因此
$$
(J_{t/N})^N f\longrightarrow P_t f\quad\text{于 }\mathcal H
$$
因为各乘子 $(1+t\lambda_j/N)^{-N}\to e^{-t\lambda_j}$ 且均在 $[0,1]$，Parseval 与支配收敛适用。每项对非负初值非负，而 $\mathcal H$ 的非负锥范数闭（例如负部是 1-Lipschitz 截断），故极限非负。由此 $P_t$ 确实为正、保常数、保质量的扩散半群；对有界 $f$，还能借正性比较 $-\|f\|_\infty\le P_t f\le\|f\|_\infty$。

## 108.4 平方误差、弱概率方程与 JKO 辨识

若初始相对密度 $h_0\in\mathcal H$、$h_0\ge0$、$\int h_0\,d\gamma=1$，令 $h_t=P_th_0$，$\mu_t=h_t\gamma$ 为概率。相对于参考概率的平衡密度为函数一（即物理密度 $r$），故 Parseval 给
$$
\|h_t-1\|_\gamma^2=\sum_{j\ge1}
e^{-2\lambda_jt}|\langle h_0,\phi_j\rangle_\gamma|^2
\le e^{-2\lambda_1t}\|h_0-1\|_\gamma^2.
$$
上一章的谱隙下界因此给完全可计算的指数率。对任意 $h_0$ 的 $L^2$ 误差谱式，最优统一速率由 $\lambda_1$ 决定；在完整概率密度类中也可取 $1+\epsilon\phi_1$（$\phi_1$ 连续有界，$\epsilon$ 充分小以保证非负）达到等号。

对 $\psi\in C^2(I)$ 且 $\psi'$ 两端为零，分部积分及特征方程给 $\langle L\psi,\phi_j\rangle_\gamma=-\lambda_j\langle\psi,\phi_j\rangle_\gamma$。利用谱展开，可先对有限部分和验证
$$
\langle h_t,\psi\rangle_\gamma-\langle h_s,\psi\rangle_\gamma
=\int_s^t\langle h_v,L\psi\rangle_\gamma\,dv.
$$
再通过 $h_v$ 的谱截断在所有 $v\ge0$ 一致 $L^2$ 收敛（尾部范数至多初值尾部范数），以及 $\psi,L\psi\in L^2$，传递到极限。因 $L\psi=\psi''-V'\psi'$，这正是第104章导出的概率弱积分方程。 $L^2$ 初值的强连续性还直接给初始概率的弱连续性。

反过来，任意概率曲线满足这一弱式与同一初始测度，逐一以 $\psi=\phi_j$ 为测试（已证 $C^2$ 及 Neumann 边界），其特征函数矩 $c_j(t)=\int\phi_j\,d\mu_t$ 满足
$$
c_j(t)-c_j(s)=-\lambda_j\int_s^tc_j(v)dv,
$$
因此唯一确定为 $c_j(0)e^{-\lambda_jt}$。由于特征函数张成在连续函数空间一致稠密，两条具有相同所有 $c_j(t)$ 的概率在每个时刻都相同。于是弱概率方程在任何已构造的解类别外也具有唯一性。若初值为平方可积相对密度，必有限熵（因为 $x\log x\le x^2$ 对 $x\ge1$），前面 JKO 极限满足同一弱方程，所以与本章谱构造一致。对于仅有限熵但非平方可积的初值，JKO 已经给出了弱曲线且上述矩论证仍证明唯一性；本章谱半群的 $L^2$ 公式则明确以平方可积初值为前提。

## 习题

<div data-mb-exercise="ch108-ex01">

由加权能量内积构造紧预解算子 $K$，证明其自伴、正、单射及紧性。

</div>
<div data-mb-exercise="ch108-ex02">

从紧谱定理推出 Neumann 特征方程，并证明特征函数有限张成在 $H^1$ 与 $C([0,1])$ 中稠密。

</div>
<div data-mb-exercise="ch108-ex03">

用正的隐式 Euler 近似证明谱半群保非负性及质量，从而能作用于平方可积相对概率密度。

</div>
<div data-mb-exercise="ch108-ex04">

由谱式证明平方误差的精确指数上界，说明最小正特征值决定锐统一速率。

</div>
<div data-mb-exercise="ch108-ex05">

证明谱半群满足概率弱方程，并用特征函数矩与一致稠密性证明弱概率解唯一，得出与 JKO 极限一致的结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百零八章)
