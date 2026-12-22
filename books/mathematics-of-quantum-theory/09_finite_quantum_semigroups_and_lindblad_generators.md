# 第九章　一步很短的量子演化，怎样保证长时间仍是通道

把一份状态每隔很短的时间更新一次，我们希望时间步缩到零时得到连续轨迹。只检查导数是否保迹并不够：任意短的更新也必须考虑与外部辅助系统合用时的矩阵正性。反过来，导数本身不是一次合法更新。本章用 Choi 矩阵在单位通道处的变化，把这个看似牵扯所有时刻的要求化为有限的生成元公式。

## 9.1 连续半群的初速度

在 $M_n$ 上，设 $(\Phi_t)_{t\ge0}$ 是范数连续的一族通道，并满足 $\Phi_0=\mathrm{id}$、$\Phi_{t+s}=\Phi_t\Phi_s$。它一定可以写为 $\Phi_t=e^{t\mathcal L}$。为看出这一点，固定足够小的 $\epsilon>0$，使 $B=\int_0^\epsilon\Phi_s\,ds$ 可逆（$\epsilon^{-1}B\to\mathrm{id}$）。则
$$
\Phi_tB=\int_t^{t+\epsilon}\Phi_s\,ds
$$
随 $t$ 可微，在零有右导数。因而 $\mathcal L=\left.\frac{d}{dt}\Phi_t\right|_{0+}$ 存在；半群式给 $\frac{d}{dt}\Phi_t=\Phi_t\mathcal L$。这是一条有限维线性常微分方程，解即所写的矩阵指数。此处的指数在「矩阵的线性映射」空间里，未必是把密度矩阵直接作幺正共轭。

## 9.2 夹住 Choi 矩阵中缺少正间隙的部分

**定理 9.1（有限维 Lindblad 生成元）。** 给定复线性映射 $\mathcal L:M_n\to M_n$，$e^{t\mathcal L}$ 对每个 $t\ge0$ 都完全正且保迹，当且仅当存在 $H=H^\dagger$ 和有限个 $J_j$，使
$$
\mathcal L(A)=-i[H,A]
+\sum_j\left(J_j A J_j^\dagger-\tfrac12 J_j^\dagger J_j A-\tfrac12 A J_j^\dagger J_j\right).
\tag{9.1}
$$

**证明。** 先证必要性。令 $\Omega=\Omega_n$ 为第七章的未归一化向量，$D=C_{\mathcal L}$，$Q=I-|\Omega\rangle\langle\Omega|/n$。由
$$
C_{e^{t\mathcal L}}=|\Omega\rangle\langle\Omega|+tD+O(t^2)
$$
得到 $D$ 自伴，且 $Q D Q\succeq0$：对 $z\perp\Omega$ 做二次型，零阶项消失，除以 $t>0$ 再取极限。不能要求整个 $D$ 非负；只有在单位通道 Choi 矩阵的零空间中，正性从一阶才开始起作用。

将 $D$ 按 $\operatorname{span}\{\Omega\}$ 和其正交补分块，可以直接写为
$$
D=Q D Q+|h\rangle\langle\Omega|+|\Omega\rangle\langle h|,\qquad
h=\frac{QD\Omega}{n}+\frac{\langle\Omega,D\Omega\rangle}{2n^2}\Omega.
\tag{9.2}
$$
由第七章，$Q D Q$ 是某个 Kraus 和 $\mathcal J(A)=\sum_jJ_j A J_j^\dagger$ 的 Choi 矩阵。另将 $h$ 写为 $\sum_a e_a\otimes G e_a$，则式 (9.2) 的后两项分别是 $A\mapsto GA$ 与 $A\mapsto AG^\dagger$ 的 Choi 矩阵。这可从 $\Omega=\sum_a e_a\otimes e_a$ 逐项核对。故 $\mathcal L(A)=\mathcal J(A)+GA+AG^\dagger$。求导保迹条件得 $\operatorname{tr}\mathcal L(A)=0$，对全部矩阵测试即得 $G+G^\dagger=-\sum_jJ_j^\dagger J_j$。取 $H=(G^\dagger-G)/(2i)$ 就是 (9.1)。

**充分性。** 对给定的 $H,J_j$，写 $G=-iH-\tfrac12\sum_jJ_j^\dagger J_j$。定义完全正的短步
$$
T_h(A)=(I+hG)A(I+hG)^\dagger+h\sum_jJ_j A J_j^\dagger,\qquad h\ge0 .
$$
它满足 $T_h=\mathrm{id}+h\mathcal L+O(h^2)$。对固定 $t$，令 $h=t/N$；每一步 $T_h$ 与 $e^{h\mathcal L}$ 的范数差为 $O(h^2)$，且各自范数 $\le1+Ch$（足够小的 $h$）。把两个 $N$ 次幂作望远镜分解，误差至多为 $N O(h^2)(1+Ch)^{N-1}\to0$。所以 $T_{t/N}^N\to e^{t\mathcal L}$；完全正因 Choi 正锥闭而保留。短步 $T_h$ 未必恰好保迹，但生成元的 (9.1) 确实有 $\operatorname{tr}\mathcal L(A)=0$，因此 $\operatorname{tr}e^{t\mathcal L}(A)$ 对时间不变，极限是保迹的。这里没有把标准显式 Euler 步 $\mathrm{id}+h\mathcal L$ 直接当成通道。

## 9.3 两能级的分量可以直接读出

设 $H=0$、$J=\sqrt{\gamma}|0\rangle\langle1|$，其中 $\gamma>0$。记 $\rho_{11}$ 为激发态占据，$\rho_{01}$ 为相应非对角元，代入 (9.1) 得
$$
\dot\rho_{11}=-\gamma\rho_{11},\qquad
\dot\rho_{00}=\gamma\rho_{11},\qquad
\dot\rho_{01}=-\tfrac{\gamma}{2}\rho_{01}.
$$
故这是例题 7.4 在 $p=1-e^{-\gamma t}$ 时的通道。一次测得的衰减参数 $p$ 不是生成元里的常数速率 $\gamma$；半群里组合时间，乘的是剩余比例 $1-p$。而若换成 $J=\sqrt{\gamma}Z$、$Z=\operatorname{diag}(1,-1)$，则只衰减非对角元，两个占据不变。

一般理论由 [Gorini、Kossakowski 与 Sudarshan](https://doi.org/10.1063/1.522979) 和 [Lindblad](https://doi.org/10.1007/BF01608499) 建立；这里给出的是有限矩阵证明，没有把结论外推到无界生成元或不满足半群式的系统。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 取 $H=0$、$J=\sqrt\gamma Z$，$\gamma>0$、$Z=\operatorname{diag}(1,-1)$。求四个矩阵元随时间的变化，把 $\Phi_t$ 写成恒等通道和 $Z$ 共轭的凸组合。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 取两个跳跃算符 $J_-=\sqrt a|0\rangle\langle1|$、$J_+=\sqrt b|1\rangle\langle0|$，其中 $a,b\ge0$、$a+b>0$，$H=0$。求唯一稳态与占据、相干的弛豫速率。当 $a,b>0$ 且两能级相差 $\Delta>0$ 时，什么时候稳态是逆温度 $\beta$ 的 Gibbs 状态？

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 对第 9.3 节的单向弛豫生成元，证明标准 Euler 步 $\mathrm{id}+h\mathcal L$ 对任意 $h>0$ 都不完全正。提示：查看 Choi 矩阵在 $|00\rangle,|11\rangle$ 上的 $2\times2$ 主子块。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 在练习 9.1 中再取 $H=(\omega/2)Z$。求非对角元的演化，并证明这份通道可以分别做 Hamilton 共轭与纯退相干，次序可换。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 令 $\mathcal L=\mathsf T-\mathrm{id}$，其中 $\mathsf T$ 是二维矩阵转置。求 $e^{t\mathcal L}$，证明它正且保迹但对每个 $t>0$ 都不是完全正。用 $Q C_{\mathcal L} Q$ 也诊断一次。

</div>
