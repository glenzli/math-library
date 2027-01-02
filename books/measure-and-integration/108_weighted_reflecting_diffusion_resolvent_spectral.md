# 第一百零八章　加权反射扩散的紧预解算子、谱半群与弱解唯一性

本章在加权 Hilbert 空间上利用能量型和 Riesz 表示定理构造紧自伴预解算子；由其特征函数展开定义反射扩散半群，并证明保持非负性、常数与总质量的性质以及平方误差衰减。再借助特征函数有限线性组合的一致范数稠密性，证明概率弱积分方程的解唯一，并建立其与 JKO 极限的对应。

## 108.1 加权能量内积及紧预解算子

取 $I=[0,1]$、$V\in C^2(I)$，$d\gamma=r dx$ 同上一章。令 $\mathcal H=L^2(\gamma)$，$\mathcal V=H^1(0,1)$，能量内积
$$
a(u,v)=\int(uv+u'v')d\gamma .
$$
以下在实 Hilbert 空间上论证；复值情形可采用相应的共轭内积。密度及其倒数有界，所以 $\mathcal V$ 关于此内积完备，且在 $\mathcal H$ 中稠密（连续或光滑函数关于通常平方可积范数的稠密性也适用于等价的加权范数）。对任意 $f\in\mathcal H$，$v\mapsto\langle f,v\rangle_\gamma$ 是 $\mathcal V$ 上有界泛函（因为 $\|v\|_\gamma\le\sqrt{a(v,v)}$）。由 Riesz 表示定理（右侧为线性连续泛函），存在唯一 $u=Kf\in\mathcal V$，满足
$$
a(u,v)=\langle f,v\rangle_\gamma,\qquad v\in\mathcal V .
$$
取 $v=u$，得到 $\|u\|_{\mathcal V}^2\le\|f\|_\gamma\|u\|_\gamma\le\|f\|_\gamma\|u\|_{\mathcal V}$，故 $\|Kf\|_{\mathcal V}\le\|f\|_\gamma$。对一维区间 $H^1$ 函数取绝对连续代表，有 $\|u\|_\infty\le\|u\|_{L^2(dx)}+\|u'\|_{L^2(dx)}$（选择满足 $|u|\le\|u\|_2$的一点，再应用微积分基本定理），且
$$
|u(x)-u(y)|\le\|u'\|_{L^2(dx)}|x-y|^{1/2}.
$$
故单位球像 $K(B_\mathcal H)$ 在连续函数空间中一致有界且等度连续，由 Arzelà–Ascoli 定理知其相对紧。因此作为 $\mathcal H\to\mathcal H$ 的算子 $K$ 紧。

对于 $f,g\in\mathcal H$，由 $a(Kf,Kg)$ 按两个变量展开可得 $\langle f,Kg\rangle_\gamma=\langle Kf,g\rangle_\gamma$，故 $K$ 自伴。取 $v=Kf$ 得 $\langle f,Kf\rangle_\gamma=a(Kf,Kf)\ge0$，若 $Kf=0$，则 $\langle f,v\rangle_\gamma=0$ 对稠密子空间 $\mathcal V$ 中的所有元素成立，故 $f=0$。由上述表示的唯一性，$K$ 为线性算子。因而 $K$ 在 Hilbert 二次型意义下为正算子，且为单射，范数不超过一。该算子具有反射扩散的 $(I-L)^{-1}$ 型预解算子的形式。本节直接由能量型定义该算子，不要求预先给出经典微分算子的闭定义域。

## 108.2 特征基及 Neumann 特征方程

由紧自伴算子的谱定理，由于 $K$ 单射，其非零特征空间的闭张成等于整个 $\mathcal H$，故可取正交归一基 $(\phi_j)$，对应正特征值 $\mu_j\in(0,1]$，特征值按重数排列趋于零，且每个正特征值重数有限。定义 $\lambda_j=\mu_j^{-1}-1\ge0$，则从 $K\phi_j=\mu_j\phi_j$ 得 $\phi_j\in\mathcal V$ 且
$$
\int\phi_j'v'\,d\gamma=\lambda_j\int\phi_j v\,d\gamma
\qquad(v\in\mathcal V).
$$
对区间内部紧支撑光滑测试函数，由弱特征方程得分布方程 $(r\phi_j')'=-\lambda_jr\phi_j$。因 $\phi_j\in H^1$ 具有区间上的连续代表，右端连续，故 $r\phi_j'$ 几乎处处等于右端连续函数的某个原函数（相差常数），具有 $C^1$ 代表。由 $r>0$ 及 $r\in C^2$，从而 $\phi_j\in C^2$。再对一般 $v\in H^1$ 分部积分，由上述方程可得 $[r\phi_j'v]_0^1=0$；可独立指定 $v$ 的两个端点值，所以 $\phi_j'(0)=\phi_j'(1)=0$。亦即
$$
L\phi_j=\phi_j''-V'\phi_j'=-\lambda_j\phi_j .
$$
常数函数一是 $\lambda=0$ 的归一化特征函数 $\phi_0=1$，因为 $\gamma$ 是概率。若 $\lambda=0$，取 $v=\phi$ 得 $\int|\phi'|^2d\gamma=0$，可知只有常数函数满足此条件，故零特征值简单。其他特征函数正交于常数且有零均值，由上一章 Poincaré 不等式可得
$$
\lambda_j=\int(\phi_j')^2d\gamma\ge\lambda_0^{\rm lb}>0,\qquad j\ge1,
$$
其中可取 $\lambda_0^{\rm lb}=\pi^2e^{-\operatorname{osc}(V)}$，若有严格正的曲率下界，可取两个下界中的较大者。将 $\lambda_j$ 按非减次序排列，记最小正值为 $\lambda_1$。

这些特征函数的有限线性组合亦在 $\mathcal V$（能量内积）中稠密。若 $u\in\mathcal V$ 与所有 $\phi_j$ 关于 $a$ 正交，则
$$
0=a(u,\phi_j)=(1+\lambda_j)\langle u,\phi_j\rangle_\gamma ,
$$
故其全部 Fourier 系数为零，$u=0$，由正交补判据得到所需稠密性。因为 $\mathcal V$ 连续嵌入 $C(I)$ 且光滑函数在 $C(I)$ 一致稠密，由特征函数的有限线性组合构成的子空间也在 $C(I)$ 一致稠密。因而可用一般的特征函数确定概率测度，不再局限于余弦特征函数。

## 108.3 谱半群的连续性、正性及守恒性

对于任意 $f\in\mathcal H$ 定义
$$
P_t f=\sum_{j\ge0}e^{-\lambda_j t}\langle f,\phi_j\rangle_\gamma\phi_j,\qquad t\ge0.
$$
在 $\mathcal H$ 中收敛，由 Parseval 恒等式知其为收缩算子；对特征系数相乘得到 $P_tP_s=P_{t+s}$，$P_0=I$，由 Parseval 恒等式将 $\|P_t f-P_s f\|_\gamma^2$ 表示为谱系数平方之和，利用乘子差的绝对值至多为 2 及支配收敛定理得到关于时间的强连续性。并且 $P_t1=1$、$\int P_t f\,d\gamma=\int f\,d\gamma$，且每个 $P_t$ 自伴。下面利用保持非负性的隐式 Euler 离散化证明半群的正性。

对任意 $\tau>0$，利用与第108.1节相同的 Riesz 表示论证，在能量内积 $a_\tau(u,v)=\int(uv+\tau u'v')d\gamma$ 下构造线性预解算子 $J_\tau f=u$（本节符号与前面熵最小化的非线性 JKO 映射含义不同），满足
$$
\int uv\,d\gamma+\tau\int u'v'\,d\gamma=\int fv\,d\gamma .
$$
若 $f\ge0$，取 $v=u_-=\max(-u,0)\in H^1$。一维绝对连续函数的截断链式法则给出 $u_-'=-u'$ 在 $\{u<0\}$ 上成立，在其余位置几乎处处为零（在零水平集上导数几乎处处为零）。所以左端为 $-\|u_-\|_\gamma^2-\tau\|u_-'\|_\gamma^2\le0$，右端非负，故 $u_-=0$，$J_\tau f\ge0$。取常数测试函数可得质量守恒。另一方面，以 $\phi_j$ 为测试函数可得 $J_\tau$ 的谱乘子为 $(1+\tau\lambda_j)^{-1}$。因此对 $t>0$，
$$
(J_{t/N})^N f\longrightarrow P_t f\quad\text{于 }\mathcal H
$$
因为各乘子 $(1+t\lambda_j/N)^{-N}\to e^{-t\lambda_j}$ 且均属于 $[0,1]$，可应用 Parseval 恒等式与支配收敛定理。每个离散近似均保持非负性，而 $\mathcal H$ 的非负锥关于范数闭（例如负部是 1-Lipschitz 截断），故极限非负。$t=0$ 时 $P_0$ 是恒等算子。由此 $P_t$ 是保持非负性、常数函数及总质量的扩散半群；对于有界 $f$，利用保持常数的性质和保非负条件对 $f$ 的上下界进行比较，可得 $-\|f\|_\infty\le P_t f\le\|f\|_\infty$。

## 108.4 平方误差衰减与概率弱方程

若初始相对密度 $h_0\in\mathcal H$、$h_0\ge0$、$\int h_0\,d\gamma=1$，令 $h_t=P_th_0$，$\mu_t=h_t\gamma$ 为概率。平衡测度相对于参考概率的密度为常数一（即相对于 Lebesgue 测度的密度为 $r$），由 Parseval 恒等式得
$$
\|h_t-1\|_\gamma^2=\sum_{j\ge1}
e^{-2\lambda_jt}|\langle h_0,\phi_j\rangle_\gamma|^2
\le e^{-2\lambda_1t}\|h_0-1\|_\gamma^2.
$$
上一章的谱隙下界从而给出显式指数衰减界。在质量归一化的平方可积初始相对密度类中，锐平方误差统一衰减指数为 $2\lambda_1$；在概率密度类中取 $1+\epsilon\phi_1$（$\phi_1$ 连续有界，$\epsilon$ 充分小以保证非负）即可达到等号。

对 $\psi\in C^2(I)$ 且 $\psi'$ 两端为零，由分部积分及特征方程可得 $\langle L\psi,\phi_j\rangle_\gamma=-\lambda_j\langle\psi,\phi_j\rangle_\gamma$。利用谱展开，可先对有限谱部分和的对应等式进行验证
$$
\langle h_t,\psi\rangle_\gamma-\langle h_s,\psi\rangle_\gamma
=\int_s^t\langle h_v,L\psi\rangle_\gamma\,dv.
$$
再通过 $h_v$ 的谱截断在全部 $v\ge0$ 一致 $L^2$ 收敛（尾部范数至多初值尾部范数），及 $\psi,L\psi\in L^2(\gamma)$，将等式传至极限。因 $L\psi=\psi''-V'\psi'$，即为第104章导出的概率弱积分方程。 $L^2$ 初值的强连续性还可推出初始概率的弱连续性。

为证明唯一性，设任意概率曲线满足这一弱式且具有同一初始测度，逐个以 $\psi=\phi_j$ 为测试函数（已证 $C^2$ 及 Neumann 边界），其特征函数矩 $c_j(t)=\int\phi_j\,d\mu_t$ 满足
$$
c_j(t)-c_j(s)=-\lambda_j\int_s^tc_j(v)dv,
$$
各矩函数有界可测，由积分方程可知其在有限时间区间绝对连续并满足相应线性微分方程，故唯一确定为 $c_j(0)e^{-\lambda_jt}$。由于特征函数有限线性组合构成的子空间在连续函数空间一致稠密，两条具有相同全部 $c_j(t)$ 的概率曲线在每个时刻均相同。因此弱概率方程的唯一性不依赖于解是否由 JKO 方法或谱半群构造。若初值为平方可积相对密度，必有限熵（因为 $x\log x\le x^2$ 对 $x\ge1$），此前构造的 JKO 极限满足同一弱方程，所以与本章谱构造一致。对于仅有限熵但非平方可积的初值，JKO 已经给出了弱曲线且上述矩论证仍证明唯一性；本章谱展开的 $L^2$ 公式则明确以平方可积初值为前提。

## 108.5 习题

<div data-mb-exercise="ch108-ex01">

由加权能量内积构造紧预解算子 $K$，证明其自伴性、正性、单射性及紧性。

</div>
<div data-mb-exercise="ch108-ex02">

从紧谱定理推出 Neumann 特征方程，并证明特征函数有限线性组合构成的子空间在 $H^1$ 与 $C([0,1])$ 中稠密。

</div>
<div data-mb-exercise="ch108-ex03">

利用保持非负性的隐式 Euler 近似证明谱半群保持非负性与总质量，从而能作用于平方可积相对概率密度。

</div>
<div data-mb-exercise="ch108-ex04">

由谱式证明平方误差的精确指数衰减上界，说明最小正特征值决定锐统一衰减指数。

</div>
<div data-mb-exercise="ch108-ex05">

证明谱半群满足概率弱方程，并利用特征函数矩及一致范数稠密性证明概率弱解的唯一性，得出与 JKO 极限一致的结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百零八章)
