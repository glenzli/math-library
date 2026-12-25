# 第三十八章　二维理想周期流的两个守恒量为何能锁住最低谱壳

在二维周期 Euler 流中，能量与涡量平方能分别守恒（第三、五章）。单个 Fourier 模态的两种能量比正好是它的 Laplace 本征值，因此如果全部波动集中在最小正本征值对应的谱壳，两个守恒量就处于一种极值关系。本章直接利用这一关系，建立对整个最低谱壳的不变性与距离稳定性；同时说明同样的论证不能自动推广到较高谱壳，更不会保证流态向某个指定的波形收敛。

## 38.1 能量与涡量平方能的谱差

取矩形周期环面
$\mathbb T^2_{L_x,L_y}=(\mathbb R/L_x\mathbb Z)\times(\mathbb R/L_y\mathbb Z)$，$L_x,L_y>0$。采用归一化面积测度 $\langle\cdot\rangle$，记 $\|f\|_2^2=\langle|f|^2\rangle$。以下讨论光滑实值解，平均速度固定为零；平均速度非零时，可用随平均速度平移的坐标化到此情形。令速度
$$
 \mathbf u=(\psi_y,-\psi_x),\qquad
 \omega=-\Delta\psi,\qquad \langle\psi\rangle=0
$$
如第四章，涡量平均为零。Euler 涡量方程为 $\partial_t\omega+\mathbf u\cdot\nabla\omega=0$。令 Fourier 波数
$k=(2\pi m/L_x,2\pi n/L_y)$（$m,n\in\mathbb Z$），涡量展开的复系数为 $\omega_k$，实值条件为 $\omega_{-k}=\overline{\omega_k}$。记 $\lambda_k=|k|^2$，在 $k\ne0$ 的集合中取最小本征值 $\lambda_1$、严格大于它的最小本征值 $\lambda_2>\lambda_1>0$。这里将重复本征值合并为一个谱壳。

由 Fourier Parseval 与 $(-\Delta)^{-1}$，动能 $E$ 与涡量平方能 $Z$ 为
$$
 E=\frac12\sum_{k\ne0}\frac{|\omega_k|^2}{\lambda_k},
 \qquad Z=\frac12\sum_{k\ne0}|\omega_k|^2.
 \tag{38.1}
$$
因此定义谱差
$$
 \mathcal D=Z-\lambda_1E
       =\frac12\sum_{\lambda_k>\lambda_1}
               (1-\lambda_1/\lambda_k)|\omega_k|^2 .
 \tag{38.2}
$$

记 $P_1$ 为向最低本征空间 $\mathcal E_1=\{\omega:-\Delta\omega=\lambda_1\omega\}$ 的 $L^2$ 正交投影。由角谱间隙，直接得到
$$
 (1-\lambda_1/\lambda_2)\|(I-P_1)\omega\|_2^2
 \le 2\mathcal D
 \le \|(I-P_1)\omega\|_2^2 .
 \tag{38.3}
$$
因此 $\mathcal D$ 测量的不是完整涡量大小，而是离开最低谱壳的距离；它不约束最低壳内部的系数组合。

## 38.2 为什么整个最低谱壳都是稳定集合

**命题 38.1（最低谱壳全是稳态）。** 若 $\omega\in\mathcal E_1$，配上零平均速度，则它是 Euler 涡量方程的稳态。

**证明。** $\psi=(-\Delta)^{-1}\omega=\omega/\lambda_1$，因此 $\mathbf u\cdot\nabla\omega=\lambda_1(\psi_y\psi_x-\psi_x\psi_y)=0$。故时间恒定的涡量满足方程。证毕。

**定理 38.2（最低谱壳的集合稳定性）。** 对任意光滑 Euler 解，在它的存在区间内
$$
 \operatorname{dist}_{L^2}(\omega(t),\mathcal E_1)
 \le \left(1-\frac{\lambda_1}{\lambda_2}\right)^{-1/2}
       \operatorname{dist}_{L^2}(\omega(0),\mathcal E_1).
 \tag{38.4}
$$
若初态恰属于 $\mathcal E_1$，则解在该存在区间内保持原稳态。

**证明。** 第三章的 Euler 守恒律给 $E(t)=E(0)$、$Z(t)=Z(0)$，也可从速度能量方程与无散输运的平方积分直接推出。故 $\mathcal D$ 恒定。正交投影的距离恰为 $\|(I-P_1)\omega\|_2$，使用 (38.3) 的下界于时刻 $t$、上界于时刻零即得 (38.4)。若初距为零，整个存在区间中都在最低谱壳；由命题 38.1 任一时刻的非线性输运均为零，故时间导数为零，解恒等于初态。证毕。

这个陈述将距离取到整个线性稳态集合，而不是到某一幅固定流函数图案。即使 (38.4) 非常紧，也不推出最低谱壳内各系数保持初值或某个指定的轨道稳定性。它说明的是所有初态在 $L^2$ 意义下，离开该集合的最大幅度受初态距约束。

**例题 38.3（方形环面）。** 取 $L_x=L_y=2\pi$，则 $\lambda_1=1$，$\lambda_2=2$。最低空间为 $\operatorname{span}\{\cos x,\sin x,\cos y,\sin y\}$。因此 $\omega(x,y)=a\cos x+b\sin y$ 对任意实数 $a,b$ 是稳态，且任意光滑解到这个四维空间的距离不超过初距乘 $\sqrt2$。它不要求这个组合只含一个方向的剪切流，两方向模式的相互输运恰好因共享本征值而消失。

## 38.3 与较高谱壳比较：守恒量可以互相抵消

若选的是某个较高本征值 $\lambda_*> \lambda_1$，形式上也可写 $\mathcal D_*=Z-\lambda_* E$。但它的 Fourier 系数权重 $1-\lambda_*/\lambda_k$ 对低于 $\lambda_*$ 的谱壳为负，对于高于 $\lambda_*$ 的谱壳为正。没有类似 (38.3) 的正差界。

**命题 38.4（高谱壳守恒量不足以锁定谱壳）。** 设 $\lambda_a<\lambda_*<\lambda_b$ 都是正 Laplace 本征值。对任一 $E_*>0$，可以找到涡量同时包含 $\lambda_a,\lambda_b$ 两个谱壳而不含 $\lambda_*$ 壳，其动能恰为 $E_*$、涡量平方能恰为 $\lambda_*E_*$。

**证明。** 令
$$
 E_a=E_*\frac{\lambda_b-\lambda_*}{\lambda_b-\lambda_a},\qquad
 E_b=E_*\frac{\lambda_*-\lambda_a}{\lambda_b-\lambda_a}.
$$
两者严格正，$E_a+E_b=E_*$ 且 $\lambda_aE_a+\lambda_bE_b=\lambda_*E_*$。选择两谱壳上分别归一化的实本征函数 $f_a,f_b$，置
$\omega=\sqrt{2\lambda_a E_a}f_a+\sqrt{2\lambda_b E_b}f_b$。两成分正交，故 (38.1) 给所述动能与涡量平方能。证毕。

这只说明这**两个守恒量**不足以给出到较高谱壳的同样稳定性结论，不是较高谱壳必定动力学不稳定的证明。若研究特定较高稳态，还可能需要线性化、更多守恒量或其他结构。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 取矩形环面 $L_x=4\pi,L_y=2\pi$。列举最小两个不同的正本征值、最低实谱壳维数，并求 (38.4) 的稳定性常数。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 在方形 $2\pi$ 环面上取初态 $\omega=a\cos x+b\cos(2y)$。求初始 $E,Z,\mathcal D$ 与最低谱壳的精确初距，根据 (38.3) 给出任意光滑存在时刻的距离上界。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 证明最低谱壳距离界可以改成速度的 $L^2$ 距离界：
$\|(I-P_1)\mathbf u(t)\|_2^2\le 2\mathcal D(0)/(\lambda_2-\lambda_1)$，其中 $P_1$ 对每个速度分量作谱壳投影。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 对存在 $\lambda_a=1,\lambda_*=2,\lambda_b=4$ 的方形环面，取 $E_*=1$。按命题 38.4 显式求 $E_a,E_b$，选用实归一化余弦构造对应涡量。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 若初态恰在能量等于 $E_*>0$ 的最低谱壳，说明涡量的 $L^2$ 范数和速度的 $L^2$ 范数的精确关系。若只知道 $Z=\lambda_1 E$，能否推出初态属于最低谱壳？

</div>
