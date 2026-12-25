# 第四十二章　周期弹性位移的横向与纵向分量，为什么可以分别求逆

第四至六章处理了 Korn 恒等式、弱解与刚体运动带来的非唯一性。周期边界提供了另一种特别清楚的理论环境：常系数各向同性弹性算子在 Fourier 空间成为每个波数上的小矩阵，而这个矩阵沿波数方向和垂直波数方向有不同的本征值。本章推导周期 Korn 恒等式及其尖锐常数，并得到周期 Lamé 静态方程在一般弱力数据下的精确解和能量估计。周期域是这里的明确数学假设，不替代一般域的边界或界面条件。

## 42.1　周期 Fourier 约定与无刚体平移子空间

取 $d\ge2$，单位角周期环面 $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$，使用概率归一化测度 $(2\pi)^{-d}dx$。实向量场的 Fourier 系数满足 $u_{-k}=\overline{u_k}$，$k\in\mathbb Z^d$。定义零平均齐次 Sobolev 空间
$$
 \dot H^s_0=\left\{u:u_0=0,\qquad
             \|u\|_{\dot H^s}^2=\sum_{k\ne0}|k|^{2s}|u_k|^2<\infty\right\}.
$$
对 $s<0$ 按周期分布理解。特别地，$\dot H^1_0$ 与零平均的 $H^1$ 向量场一致，范数为 $\|\nabla u\|_2$（Parseval）。常位移没有应变；去掉零模就是去除周期域中这一平移自由度。通常空间内的非零刚体转动并不是环面上的周期向量场。

记 $\operatorname{sym}\nabla u=\varepsilon(u)=(\nabla u+(\nabla u)^{\mathsf T})/2$。以下矩阵的平方范数为 Frobenius 范数，向量使用 Euclidean 范数；在 Fourier 系数上按复模平方计算。

**定理 42.1（周期 Korn 恒等式）。** 对任意周期 $H^1$ 实向量场，
$$
 2\|\varepsilon(u)\|_2^2=\|\nabla u\|_2^2+\|\operatorname{div}u\|_2^2 .
 \tag{42.1}
$$
特别地，
$$
 \tfrac12\|\nabla u\|_2^2\le\|\varepsilon(u)\|_2^2\le\|\nabla u\|_2^2
 \tag{42.2}
$$
两端常数均尖锐。在零均值子空间，零应变只能来自零位移。

**证明。** 对单一 Fourier 系数 $u_k$，应变系数为 $\frac i2(u_k\otimes k+k\otimes u_k)$。把平方 Frobenius 范数展开得
$$
 2|\varepsilon(u)_k|_{\mathrm F}^2
      =|k|^2|u_k|^2+|k\cdot u_k|^2.
$$
由 Parseval 求和即得 (42.1)，再用 $0\le|k\cdot u_k|^2\le|k|^2|u_k|^2$ 得 (42.2)。取非零实单模 $u=a\sin(k\cdot x)$，若 $a\perp k$ 则前一不等式等号，若 $a\parallel k$ 则后一不等式等号，均存在。若零应变，则 (42.1) 迫使所有非零 Fourier 系数为零；再由均值零得到零位移。证毕。

## 42.2　横向、纵向投影与周期 Lamé 矩阵

设 Lamé 常数 $\mu>0$、$\lambda\in\mathbb R$，在本章周期常系数情形进一步要求 $\lambda+2\mu>0$。应力关系 $\sigma(u)=2\mu\varepsilon(u)+\lambda(\operatorname{div}u)I_d$，静态平衡写作
$$
 -\operatorname{div}\sigma(u)
 =-\mu\Delta u-(\lambda+\mu)\nabla\operatorname{div}u=f .
 \tag{42.3}
$$
允许 $f\in \dot H^{-1}_0$，即均值零的周期分布，以 $H^{-1}$ 与 $H^1$ 对偶解释平衡。

固定非零 $k$，定义纵向投影 $P_\parallel(k)=kk^{\mathsf T}/|k|^2$ 和横向投影 $P_\perp(k)=I_d-P_\parallel(k)$。它们均为对称幂等，积为零，并且和为单位阵。Fourier 符号为
$$
 \mathsf A(k)=|k|^2\bigl(\mu P_\perp(k)
                           +(\lambda+2\mu)P_\parallel(k)\bigr).
 \tag{42.4}
$$
这是因为 $-\nabla\operatorname{div}$ 的符号为 $kk^{\mathsf T}$。横向分量的刚度为 $\mu|k|^2$，纵向分量的刚度为 $(\lambda+2\mu)|k|^2$。

**定理 42.2（周期 Lamé 方程精确逆）。** 对上述数据，存在唯一 $u\in\dot H^1_0$ 满足 (42.3)，其 Fourier 系数为
$$
 u_k=\frac1{|k|^2}\left[
       \frac{P_\perp(k)f_k}{\mu}
       +\frac{P_\parallel(k)f_k}{\lambda+2\mu}\right],
       \qquad k\ne0 .
 \tag{42.5}
$$
且对任何 $f\in\dot H^s_0$（$s\in\mathbb R$），精确范数估计为
$$
 \|u\|_{\dot H^{s+2}}\le
       \frac{\|f\|_{\dot H^s}}{\min(\mu,\lambda+2\mu)} .
 \tag{42.6}
$$

**证明。** 因互补投影，直接乘 (42.5) 与 (42.4) 得 $f_k$，且当两个本征值都正时每个非零模态逆唯一。对任意实 $s$，逐波数计算
$$
 |k|^{2s+4}|u_k|^2
 =|k|^{2s}\!\left(\frac{|P_\perp f_k|^2}{\mu^2}
                 +\frac{|P_\parallel f_k|^2}{(\lambda+2\mu)^2}\right).
$$
求和即得 (42.6)，$s=-1$ 保证弱解在 $\dot H^1_0$；更一般的 $s$ 也保证相应 Sobolev 解。实数据的共轭对称频率关系被这些实且关于 $k$ 偶的投影保留，故所得解实值。唯一性由每个非零模态可逆及零均值条件得到。取力的单一实模态沿较小刚度对应子空间，就达到 (42.6) 的等号。证毕。

条件 $\mu>0,\lambda+2\mu>0$ 在这类周期梯度积分的理论中足够；若要各点的所有对称应变张量上的局部弹性能严格正定，则还需 $\lambda+2\mu/d>0$。这两个条件不同。这里不把周期非零 Fourier 模可逆性误当作对任意应变张量的局部材料稳定性条件。

## 42.3　周期弱变分及能量中的两种刚度

定义对实向量场的能量
$$
 J_\lambda(u)=\mu\|\varepsilon(u)\|_2^2
               +\frac\lambda2\|\operatorname{div}u\|_2^2
               -\langle f,u\rangle .
 \tag{42.7}
$$
应用 (42.1) 与 Fourier 分解，其二次项恰为
$$
 \tfrac12\sum_{k\ne0}|k|^2\!
  \left(\mu|P_\perp u_k|^2+(\lambda+2\mu)|P_\parallel u_k|^2\right).
 \tag{42.8}
$$
它在零平均 $\dot H^1_0$ 上强制正定。由第一变分及周期分部积分，临界点即弱方程 (42.3)。

**命题 42.3（精确极小能量）。** 设 $u_*$ 是定理42.2 的解，则
$$
 \min_{\dot H^1_0}J_\lambda
 =J_\lambda(u_*)=-\frac12\sum_{k\ne0}\frac1{|k|^2}
 \left(\frac{|P_\perp f_k|^2}{\mu}
               +\frac{|P_\parallel f_k|^2}{\lambda+2\mu}\right).
 \tag{42.9}
$$
且 $J_\lambda(u)-J_\lambda(u_*)$ 等于 (42.8) 作用在 $u-u_*$ 上。

**证明。** (42.8) 对应双线性形式 $a_\lambda$，由平衡解 $a_\lambda(u_*,v)=\langle f,v\rangle$。代入 $J_\lambda(u)=a_\lambda(u,u)/2-\langle f,u\rangle$，交叉项相消，直接得到差为 $a_\lambda(u-u_*,u-u_*)/2$，非负且仅当两者相等时为零。最小值为 $-\langle f,u_*\rangle/2$，再代入 (42.5) 正交分解即 (42.9)，$f\in\dot H^{-1}_0$ 保证绝对收敛。证毕。

**例题 42.4。** 在二维环面取 $f(x,y)=(\cos x,\sin x)$。第一个分量沿波数方向，第二分量垂直；因此
$$
 u(x,y)=\left(\frac{\cos x}{\lambda+2\mu},
                    \frac{\sin x}{\mu}\right).
$$
两个载荷分量振幅相同，却在不同刚度下产生不同位移。这个简单周期模式将用于下一章的不可压极限：保持 $\mu$ 不变而让 $\lambda$ 趋无穷时，纵向位移消失，横向部分保持，但压力可能仍然非零。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 在二维环面分别取 $u=(0,\sin x)$ 与 $u=(\sin x,0)$，直接计算 $\|\nabla u\|_2^2,\|\varepsilon(u)\|_2^2,\|\operatorname{div}u\|_2^2$，核对 (42.2) 两端达到。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 证明 $P_\perp(k)$ 与 $P_\parallel(k)$ 互为正交投影。若 $f=\nabla\phi$ 且 $\phi$ 周期光滑，说明何种分量存在，并求相应零平均 $u$ 的 Fourier 系数。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 对 $d=3,\mu=1,\lambda=-1$，判断 (42.4) 的两个刚度常数是否为正，并计算纯体积应变张量 $\varepsilon=I_3$ 的点态能量密度 $\mu|\varepsilon|^2+\lambda(\operatorname{tr}\varepsilon)^2/2$。说明为何这不违背周期能量正定。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对例题42.4 直接求 $\langle f,u\rangle$ 以及最小能量，并核对 (42.9)。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 若允许 $u$ 具有任意均值，证明周期方程的解存在必须满足 $f_0=0$；若 $f_0=0$，说明全部解与零平均解的关系。

</div>
