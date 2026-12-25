# 第三十九章　加入黏性后，最低谱壳为什么可能成为长时间流态的首项

上一章得到理想二维周期流到最低谱壳的距离稳定性。加入黏性以后，能量和涡量平方能不再守恒，它们会以不同的速度衰减。透过相同的谱差，我们将证明较高模态的总涡量衰减速度至少由第二个不同本征值控制，并进一步研究最低谱壳的缩放系数是否收敛。结论只针对无体力、零平均速度的光滑周期流；不将一般有壁面或受驱流动混入同一个渐近式。

## 39.1 谱差自身也有耗散

设 $\nu>0$，$\omega(t)$ 是上一章环面上在 $t\in[0,\infty)$ 给定的光滑无体力 Navier–Stokes 涡量解，具有零平均速度，即
$$
 \partial_t\omega+\mathbf u\cdot\nabla\omega=\nu\Delta\omega,\qquad
 \mathbf u=(\psi_y,-\psi_x),\quad -\Delta\psi=\omega .
$$
沿用 $E,Z,\lambda_1,\lambda_2,\mathcal D,P_1$ 的定义。设 $J=\frac12\|\nabla\omega\|_2^2$，第五章的能量账给出 $E'=-2\nu Z,\ Z'=-2\nu J$（第五章所记 $D$ 在此作 $J$，以不与谱差混淆）。

**定理 39.1（谱差的第二壳衰减）。** 对每个 $t\ge0$，
$$
 \mathcal D(t)\le e^{-2\nu\lambda_2 t}\mathcal D(0),\qquad
 \|(I-P_1)\omega(t)\|_2\le C_h e^{-\nu\lambda_2 t},
 \tag{39.1}
$$
其中 $C_h=\sqrt{2\mathcal D(0)/(1-\lambda_1/\lambda_2)}$。此外，全涡量满足 $\|\omega(t)\|_2\le \|\omega(0)\|_2 e^{-\nu\lambda_1t}$。

**证明。** 由 (38.2) 和能量恒等式，非线性项在整体两种二次矩的导数中都消失，故
$$
 \mathcal D'
 =-2\nu(J-\lambda_1 Z)
 =-\nu\sum_{\lambda_k>\lambda_1}(\lambda_k-\lambda_1)|\omega_k|^2 .
$$
每项的权重 $(\lambda_k-\lambda_1)=\lambda_k(1-\lambda_1/\lambda_k)$ 至少为 $\lambda_2(1-\lambda_1/\lambda_k)$，所以 $\mathcal D'\le-2\nu\lambda_2\mathcal D$。Gronwall 给第一式，而 (38.3) 给第二式。最后 $J\ge\lambda_1 Z$ 是 Fourier 谱的正下界，故 $Z'\le-2\nu\lambda_1 Z$，取平方根即得全涡量的范数估计。证毕。

这给出一个有明确指数的相对高模态控制。即使非线性不断在不同角阶之间转移能量，这两个二次积分仍然对慢速和快速谱壳的差给出一个统一约束。

## 39.2 缩放后最低谱壳系数的极限

令 $\omega_1=P_1\omega$、$\omega_h=(I-P_1)\omega$，由零平均速度 Biot–Savart 关系将速度也分为 $\mathbf u_1,\mathbf u_h$。最低谱壳内的纯非线性项恒为零：
$\mathbf u_1\cdot\nabla\omega_1=0$（命题 38.1）。高壳范数由 (39.1) 约束。对低壳投影后的非线性项，还可借助低壳空间有限维的光滑性，得到比朴素全局范数更好的指数。

**引理 39.2（最低壳的非线性输入可积）。** 存在常数 $C$ 只依赖环面、初始 $Z$ 与 $\mathcal D$，使
$$
 \|P_1(\mathbf u\cdot\nabla\omega)(t)\|_2
 \le C e^{-\nu(\lambda_1+\lambda_2)t}.
 \tag{39.2}
$$

**证明。** 取任意实正交归一的最低壳基 $\varphi_1,\ldots,\varphi_N$。它们光滑且梯度有界。周期分部积分和无散速度给
$$
 \langle(\mathbf u\cdot\nabla\omega)\varphi_j\rangle
 =-\langle\omega\,\mathbf u\cdot\nabla\varphi_j\rangle.
$$
纯低壳项 $\langle(\mathbf u_1\cdot\nabla\omega_1)\varphi_j\rangle=0$，扣除对应项后绝对值不超过
$$
 \|\nabla\varphi_j\|_\infty
       \big(\|\omega_1\|_2\|\mathbf u_h\|_2
           +\|\omega_h\|_2\|\mathbf u_1\|_2
           +\|\omega_h\|_2\|\mathbf u_h\|_2\big).
$$
由 Fourier 重构，低壳速度范数为 $\|\omega_1\|_2/\sqrt{\lambda_1}$，高壳速度范数至多 $\|\omega_h\|_2/\sqrt{\lambda_2}$。结合 (39.1) 和全涡量估计，上式至多常数乘以
$e^{-\nu(\lambda_1+\lambda_2)t}+e^{-2\nu\lambda_2 t}$。因 $\lambda_2>\lambda_1$，可用首项控制，最后对有限基的系数平方求和并取根号，得结论。证毕。

**定理 39.3（最低壳渐近的系数存在）。** 有一个 $\omega_\infty\in\mathcal E_1$（可能为零），使
$$
 \|\omega(t)-e^{-\nu\lambda_1t}\omega_\infty\|_2
 =O(e^{-\nu\lambda_2 t}),\qquad t\to\infty .
 \tag{39.3}
$$
最低壳本身满足更强的余项估计
$$
 \|\omega_1(t)-e^{-\nu\lambda_1t}\omega_\infty\|_2
 =O(e^{-\nu(\lambda_1+\lambda_2)t}).
 \tag{39.4}
$$

**证明。** 投影涡量方程到最低壳，
$$
 \frac d{dt}(e^{\nu\lambda_1 t}\omega_1(t))
 =-e^{\nu\lambda_1t}P_1(\mathbf u\cdot\nabla\omega)(t).
$$
由引理 39.2，右侧范数至多 $C e^{-\nu\lambda_2t}$，在 $[0,\infty)$ 上可积。因此就有
$$
 \omega_\infty=\omega_1(0)-\int_0^\infty
       e^{\nu\lambda_1 s}P_1(\mathbf u\cdot\nabla\omega)(s)\,ds
$$
这一最低壳内的极限。积分的从 $t$ 到无穷尾范数至多 $C(\nu\lambda_2)^{-1}e^{-\nu\lambda_2 t}$。再乘 $e^{-\nu\lambda_1t}$ 得 (39.4)；加上高壳的 (39.1) 给 (39.3)。证毕。

此极限的系数一般不是初始最低壳投影：它还包含非线性输入在时间上的有限积分。如果 $\omega_\infty\ne0$，缩放 $e^{\nu\lambda_1t}\omega(t)$ 收敛到一个非零最低壳涡量；如果为零，该式只保证解至少以较快的速度衰减，而不能从这一步知道下一个主导壳是否存在或是哪一个。

## 39.3 能量比与精确例外

**推论 39.4。** 若 $\omega_\infty\ne0$，则
$$
 e^{2\nu\lambda_1t} Z(t)\longrightarrow\frac12\|\omega_\infty\|_2^2,\qquad
 e^{2\nu\lambda_1t} E(t)\longrightarrow
       \frac1{2\lambda_1}\|\omega_\infty\|_2^2 .
 \tag{39.5}
$$
并且 $Z(t)/E(t)=\lambda_1+O(e^{-2\nu(\lambda_2-\lambda_1)t})$。

**证明。** 由 (39.3) 乘 $e^{\nu\lambda_1t}$，得到全涡量的 $L^2$ 收敛；速度由从平均零涡量到 $L^2$ 向量场的有界线性 Fourier 重构给出（算子范数至多 $1/\sqrt{\lambda_1}$）。最低壳中速度范数平方恰为涡量范数平方除以 $\lambda_1$，遂给两条极限。由 (39.5)，$E(t)$ 最终为正且至少为正的常数乘以 $e^{-2\nu\lambda_1t}$。因为 $Z/E-\lambda_1=\mathcal D/E$，再结合 (39.1) 的 $\mathcal D$ 指数界，即得比值的结论。证毕。

**例题 39.5（并非每个解都出现最低壳首项）。** 对任意正 Laplace 本征值 $\lambda$ 及其非零实本征函数 $\omega_0$，令
$\omega(t)=e^{-\nu\lambda t}\omega_0$。因为 $\psi(t)=\omega(t)/\lambda$，输运项为零，又 $\nu\Delta\omega=-\nu\lambda\omega$，这恰是原非线性方程的光滑解。若 $\lambda>\lambda_1$，其最低壳系数始终为零，所以 (39.3) 的 $\omega_\infty=0$。若 $\lambda=\lambda_1$，最低壳首项恰为初态，(39.3) 的余项为零。这两个简单精确解说明定理必须保留 $\omega_\infty$ 可能为零的情形。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 在 $2\pi$ 方形周期环面，若 $\omega(0)=a\cos(2x)$，验证对应的纯壳光滑解的 $E,Z,\mathcal D$ 全部随时间的精确衰减式。它的 $\omega_\infty$ 是多少？

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 设 $2\pi$ 方形环面上的某光滑解初态为 $\omega(0)=a\cos x+b\cos(2y)$。由 (39.1) 求高壳涡量的统一范数上界，并与无黏性 (38.4) 比较。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 若从一开始 $\mathcal D(0)=0$，证明此情形下定理 39.3 的极限系数恰为 $\omega(0)$，并给出全解。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 根据定理 39.3，证明若 $\omega_\infty=0$，则全涡量与速度的 $L^2$ 范数为 $O(e^{-\nu\lambda_2t})$。是否一定存在非零速率为 $\nu\lambda_2$ 的首项？给反例。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 利用引理 39.2 中的方法，说明如果不扣除纯低壳项，仅用 $\|\omega(t)\|_2\|\mathbf u(t)\|_2$ 控制最低壳非线性系数，仍能证明 $\omega_\infty$ 存在；得到的最低壳余项界是什么？它和 (39.4) 有何区别？

</div>
